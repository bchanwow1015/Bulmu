"""우리 방 롤 전적 · 베스트/워스트 미니앱 백엔드.

fow.lol 공개 전적 페이지를 읽어 6인방 최근 전적을 정리한다.
- 오늘의 베스트(MVP)·워스트(범인): **오늘(KST 00:00~23:59) 같은 팀 2명 이상이 함께 뛴 경기**만.
  날짜는 요청마다 새로 계산하므로 자정이 지나면 자동으로 새 날짜 0판부터 시작한다.
- 경기 보드·누적 MVP·범인왕: 같은 팀 2명 이상이 함께 뛴 경기를 DATA_DIR/squad_history.json에
  영구 누적해(최근 30판 밖으로 밀려나도 남는다) 지난 날짜 판까지 날짜별로 보여준다.
- 전체 승률 1등 카드는 오늘과 무관하게 멤버별 최근 전적을 그대로 쓴다.
- /api/load     : 저장된 최신 전적(캐시)을 돌려준다.
- /api/refresh  : fow.lol에서 새로 받아 캐시와 누적 기록을 갱신한다.
- /api/vote     : 오늘의 범인 투표를 한 표 담는다.
"""
import hashlib
import html
import itertools
import json
import os
import re
import threading
import time
import urllib.parse
from concurrent.futures import CancelledError, ThreadPoolExecutor, as_completed
from concurrent.futures import TimeoutError as FuturesTimeoutError
from datetime import datetime, timedelta, timezone

from flask import Flask, jsonify, request

app = Flask(__name__)

DATA_DIR = os.environ.get("DATA_DIR", ".")
CACHE_PATH = os.path.join(DATA_DIR, "squad_cache.json")
HISTORY_PATH = os.path.join(DATA_DIR, "squad_history.json")
VOTE_PATH = os.path.join(DATA_DIR, "votes.json")
REFRESH_PATH = os.path.join(DATA_DIR, "last_refresh.json")     # 마지막으로 fow.lol 갱신+재수집이 끝난 시각
REFRESH_INFLIGHT = os.path.join(DATA_DIR, "refresh_inflight")  # 지금 갱신 중인 요청 표시 — 겹쳐 돌지 않게
LOCK = threading.Lock()

BASE = "https://www.fow.lol"
HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/120.0 Safari/537.36",
    "Accept-Language": "ko-KR,ko;q=0.9",
    "Cookie": "hl=ko_KR; lang=ko_KR; rg=KR",
}
CACHE_MAX_AGE = 60 * 15  # 새 판은 5분마다 확인해 자동 갱신된다 — 그보다 묵은 캐시는 화면이 열릴 때 한 번 다시 받는다
LOAD_REFRESH_GAP = 30    # GET /api/load 가 스스로 갱신을 다시 돌리는 최소 간격(초) — 앱을 열면 최신, 곧바로 한 번 더 부르면 캐시
# ---------------------------------------------------------------- 요청 시간 예산
# 피클 미니앱 백엔드는 요청 하나에 10초를 준다. 넘기면 앱은 답을 못 받은 것으로 보고 실패한다.
# 그래서 load·refresh 는 이 예산 안에서만 바깥 네트워크를 기다리고, 시간이 모자라면 그때까지
# 모인 최신 값(또는 캐시)으로 곧바로 200 을 답한다 — 남은 일은 다음 요청·다음 갱신이 이어받는다.
HARD_BUDGET = 7.2        # 요청 하나의 하드 한도(초) — 10초에 2.8초 여유를 남긴다
LOAD_HARD = HARD_BUDGET  # 실제로 답해야 하는 시각의 기준 — 모든 단계가 이 시각에서 역산한다
LOAD_RENEW_BUDGET = 3.0  # load 한 번에서 fow.lol 갱신(renew)에 쓰는 최대 시간(초)
REFRESH_RENEW_BUDGET = 3.4  # refresh 한 번에서 fow.lol 갱신(renew)에 쓰는 최대 시간(초)
REFRESH_LEASE = 25.0     # '갱신 중' 표시가 이 시간을 넘으면 죽은 요청으로 보고 다시 잡는다
DETAIL_GAMES = 24      # 오늘 함께 뛴 경기는 최대 이만큼까지 상세를 받아 오늘 베스트/워스트에 쓴다
KEEP_DETAILS = 90
DETAIL_VERSION = 5
DETAIL_DEADLINE = 4.0  # 한 요청에서 상세를 받아오는 데 쓸 수 있는 시간(초) — 요청 예산 7.2초 안에서
BACKFILL_GAMES = 10    # 새로고침 1회에 지난 날짜 판의 상세를 채워 넣는 최대 판 수
BACKFILL_TRIES = 3     # 상세가 계속 안 오는 판은 세 번까지만 다시 시도한다
BOARD_GAMES = 14       # 경기 보드에 상세까지 내려보내는 누적 판 수 (초기 데이터 64KB 한도 — 카드·뉴스·패치까지 실어 보낸다)
KST = timezone(timedelta(hours=9))
WEEKDAY_KO = ("월", "화", "수", "목", "금", "토", "일")

# ---------------------------------------------------------------- 롤체(TFT) 모드
# **MetaTFT(api.metatft.com)** 의 공개 프로필을 읽어 롤체 계정(TFT_MEMBERS)의 전적을 모은다.
#  · 프로필 하나로 티어·랭크·LP·시즌 판수·TOP4·최근 판 요약(기물·아이템·시너지)이 다 온다.
#  · 한 판의 로비 8명은 match_data_url(CDN JSON)에서 받는다 — 우리 2명 이상이 함께한 판만 새로 받는다.
#  · 프로필 조회(lookup_by_riotid)만으로는 MetaTFT 의 summoner.last_refreshed 가 멈춘 채로 와서
#    몇 시간 전 판까지만 보일 때가 있다 — 그래서 계정마다 refresh_by_riotid(POST)를 먼저 걸어
#    '라이엇에서 새 판을 다시 긁어라'를 시키고, 곧바로 lookup 으로 그 판을 받는다(_mt_refresh_all).
#  · MetaTFT 가 통째로 막히면 기존 롤체지지(tft.dakgg.io) 경로로 한 번 더 시도한다(TFT_SOURCE=dakgg 로 고정 가능).
# 티어·랭크·LP·시즌 판수·TOP4 는 시즌 리그 값(권위 있는 값)이고, 평균 등수·1등 횟수·최근 등수는
# 받아 온 최근 판에서 직접 센다 — 그래서 화면에도 '최근 N판' 기준이라고 적는다.
TFT_SOURCE = (os.environ.get("TFT_SOURCE") or "metatft").strip().lower()
TFT_MT_API = "https://api.metatft.com/public/profile/lookup_by_riotid/kr"   # /{gameName}/{tagLine}
TFT_MT_REFRESH_API = "https://api.metatft.com/public/profile/refresh_by_riotid/kr"  # /{gameName}/{tagLine} — POST 로 갱신을 건다
TFT_MT_WORKERS = 10     # 10계정 동시 조회(실측 0.7초) — 계정마다 요청 하나면 끝난다
TFT_REFRESH_CAP = 1.0   # refresh_by_riotid 를 9계정 병렬로 쏘고 기다리는 최대 시간(초, 실측 0.5초)
TFT_LOOKUP_RESERVE = 1.1  # 그 갱신 뒤 lookup_by_riotid 에 남겨 두는 시간(초)
TFT_MT_LOBBY_N = 8      # 한 번 수집에 새로 받는 로비(8명) 수 — 나머지는 다음 수집에서 채운다
TFT_API = "https://tft.dakgg.io/api/v1"                         # (예비) 롤체지지 공개 API
TFT_PATH = os.path.join(DATA_DIR, "tft_cache.json")
TFT_INFLIGHT = os.path.join(DATA_DIR, "tft_inflight")      # 지금 롭체 수집 중 표시 — 겹쳐 돌지 않게
TFT_NAMES_PATH = os.path.join(DATA_DIR, "tft_names.json")
TFT_SEASON_FALLBACK = "set19"
TFT_TTL = 30           # 롤체 캐시 수명(초) — 앱을 열거나 새로고침하면 이 간격으로 스스로 새로 받는다
TFT_BUDGET = 5.0       # POST /api/tft/refresh 한 번에 쓰는 최대 시간(초)
TFT_LOAD_CAP = 2.6     # GET /api/load 안에서 롤체 갱신(refresh+lookup)에 쓰는 최대 시간(초) — LoL 갱신과 병렬로 돌아 7.2초 예산 안에
TFT_REQ_TIMEOUT = 4.0  # API 요청 하나의 타임아웃(초)
TFT_PAGE = 10          # (롤체지지 경로에서) 멤버당 받아 두는 최근 판 수
TFT_FEED = 10          # 화면 '최근 롤체 매치'에 싣는 판 수
TFT_TODAY_CHIPS = 12   # '오늘의 성적' 카드에 싣는 등수 칩 수(한 계정 하루 판수 상한)
TFT_LEASE = 25.0       # '수집 중' 표시가 이 시간을 넘으면 죽은 요청으로 보고 다시 잡는다
TFT_QUEUE_KO = {1100: "랭크", 1090: "일반", 1160: "더블업", 1130: "터보"}
TFT_LEAGUE_KO = {"RANKED_TFT": "랭크", "RANKED_TFT_DOUBLE_UP": "더블업", "RANKED_TFT_TURBO": "터보"}
TFT_TIER_IX = {"IRON": 1, "BRONZE": 2, "SILVER": 3, "GOLD": 4, "PLATINUM": 5, "EMERALD": 6,
               "DIAMOND": 7, "MASTER": 8, "GRANDMASTER": 9, "CHALLENGER": 10}
TFT_ROMAN = {"I": 1, "II": 2, "III": 3, "IV": 4}

# fow.lol은 한꺼번에 물리면 429(Too Many Requests)를 준다 — 상세 요청은 조금씩 띄어 보낸다
_RATE_LOCK = threading.Lock()
_RATE_GAP = 0.3
_RATE_LAST = [0.0]


def _throttle():
    with _RATE_LOCK:
        wait = _RATE_GAP - (time.time() - _RATE_LAST[0])
        if wait > 0:
            time.sleep(wait)
        _RATE_LAST[0] = time.time()


def today_kst():
    """KST 기준 오늘 날짜(YYYY-MM-DD). 자정이 지나면 다음 요청부터 새 날짜가 된다."""
    return datetime.now(KST).strftime("%Y-%m-%d")

MEMBERS = [
    {"key": "doma", "real": "이병찬", "name": "도마악", "tag": "KR1"},
    {"key": "chan", "real": "김찬헌", "name": "노숙자양말도둑", "tag": "KR1"},
    {"key": "baek", "real": "이백희", "name": "부실한", "tag": "9940"},
    {"key": "seung", "real": "정승빈", "name": "하코늘코", "tag": "KR1"},
    # 정승빈은 계정이 둘이다 — key 는 계정마다 다르고, 전적·카드·MVP 는 계정별로 따로 센다 (합산하지 않는다)
    {"key": "seung2", "real": "정승빈", "name": "큐돌리기좋은시간", "tag": "KR1"},
    {"key": "young", "real": "조영준", "name": "닉네임이어떻게돼", "tag": "0809"},
    {"key": "sehyun", "real": "박세현", "name": "드럼통찢고나온사람", "tag": "KR2"},
    {"key": "choi", "real": "최영준", "name": "국산한반두", "tag": "KR1"},
    {"key": "song", "real": "송찬영", "name": "니네할머니쩔더라", "tag": "KR1"},
]
MEMBER_BY_FULL = {(m["name"] + "#" + m["tag"]).lower(): m["key"] for m in MEMBERS}
MEMBER_KEYS = {m["key"] for m in MEMBERS}
# 계정 → 사람. 한 사람이 계정을 여럿 가질 수 있으므로 '우리 방 2명 이상' 판정은 계정 수가 아니라 사람 수로 센다.
PERSON_OF = {m["key"]: m["real"] for m in MEMBERS}

# ---------------------------------------------------------------- 롤체(TFT) 전용 계정표
# 협곡 탭(전적·능력치·자동 갱신)은 위 MEMBERS 9계정 그대로 두고, **롤체 탭만** 이 표를 쓴다.
# 박세현의 부캐 '날 두#CR7' 는 롤체에서만 도는 계정이라 협곡 쪽에는 넣지 않는다.
TFT_EXTRA = [
    {"key": "sehyun2", "real": "박세현", "name": "날 두", "tag": "CR7"},
]
TFT_MEMBERS = list(MEMBERS) + TFT_EXTRA
TFT_MEMBER_BY_KEY = {m["key"]: m for m in TFT_MEMBERS}
TFT_MEMBER_BY_FULL = {(m["name"] + "#" + m["tag"]).lower(): m["key"] for m in TFT_MEMBERS}
# 롤체판 계정 → 사람. 박세현 본캐와 부캐가 같은 판에 있어도 '함께한 사람'은 1명으로 센다.
TFT_PERSON_OF = {m["key"]: m["real"] for m in TFT_MEMBERS}
# 필승조합 탭 — 상세의 진영 5칸 순서가 실제 라인 순서다 (인게임 스카우팅의 LANE_BY_SLOT 과 같은 규칙)
LANE_NAMES = ("탑", "정글", "미드", "원딜", "서폿")
LANE_INDEX = {name: i for i, name in enumerate(LANE_NAMES)}
COMP_NO_LANE = ("칼바람", "아레나", "집중포화")   # 라인이 없는 모드 — 라인·조합 집계에서 뺀다


def _has_lanes(queue):
    """소환사의 협곡처럼 라인이 있는 큐인지 — 칼바람·아레나처럼 라인이 없는 모드는 라인을 붙이지 않는다."""
    q = queue or ""
    return not any(k in q for k in COMP_NO_LANE)
COMP_MIN_COMBO = 3          # 듀오·트리오 랭킹에 올리는 최소 '함께 뛴 판'

QUEUE_MAP = {
    "개인/2인전": "솔로랭크", "자유 5대5 대전": "자유랭크", "자유랭크": "자유랭크",
    "솔로랭크": "솔로랭크", "일반게임": "일반", "칼바람": "칼바람", "아레나": "아레나",
    "집중포화": "집중포화", "Ranked Solo": "솔로랭크", "Ranked Flex": "자유랭크",
    "Normal": "일반", "ARAM": "칼바람", "Arena": "아레나",
}


def _text(s):
    s = re.sub(r"<br\s*/?>", " ", s, flags=re.I)
    s = re.sub(r"<[^>]+>", "", s)
    return html.unescape(s).strip()


def _num(s):
    try:
        return float(str(s).replace(",", "").replace("%", ""))
    except Exception:
        return None


def _left(deadline, floor=0.0):
    """deadline(epoch)까지 남은 시간(초). deadline 이 없으면 넉넉히."""
    if not deadline:
        return 999.0
    return max(floor, deadline - time.time())


def _get(session, path, timeout=9, deadline=None):
    """fow.lol HTML 한 장. deadline 이 있으면 그 안에서만 기다린다(요청 한도 10초)."""
    if deadline:
        timeout = max(0.8, min(timeout, _left(deadline, 0.8)))
    r = session.get(BASE + path, timeout=timeout, headers=HEADERS)
    r.raise_for_status()
    return r.text


# ---------------------------------------------------------------- fow 갱신(renew)
# fow.lol 은 /find/kr/... 페이지를 읽기만 해서는 라이엇 서버의 새 전적을 긁어오지 않는다.
# 페이지의 Update(.refresh_sid) 버튼이 부르는 POST /api/renew 를 progress 가 100 이 될
# 때까지 불러야 그때 새 판이 반영된다. (2026-12-12 확인: 본문 ikey·sid·region·tried,
# 응답 {"progress":0~100}, 999 는 오류. ikey 는 '소환사명-지역' 소문자 = 페이지 data-ikey)
RENEW_GAP = 0.25     # renew 요청 사이 최소 간격(초) — 429(Too Many Requests) 방지
RENEW_TRIES = 5      # 멤버 한 명당 최대 호출 횟수 (tried=1..5)
RENEW_POLL = 0.3     # progress<100 인 멤버를 다시 물어보기 전에 쉬는 시간(초)
RENEW_BUDGET = 2.8   # 갱신(renew)에 쓰는 전체 시간(초) — 요청 예산 7.2초 안에서
_RENEW_LOCK = threading.Lock()
_RENEW_LAST = [0.0]


def _renew_pace():
    """renew 요청을 RENEW_GAP 간격으로 띄운다."""
    with _RENEW_LOCK:
        wait = RENEW_GAP - (time.time() - _RENEW_LAST[0])
        if wait > 0:
            time.sleep(wait)
        _RENEW_LAST[0] = time.time()


def _renew_once(session, ikey, sid, tried, timeout=5):
    """POST /api/renew 1회. progress(0~100, 999=오류) / 실패(429·타임아웃)면 None."""
    _renew_pace()
    try:
        r = session.post(BASE + "/api/renew",
                         data={"ikey": ikey, "sid": sid, "region": "kr", "tried": tried},
                         timeout=max(0.8, timeout), headers=HEADERS)
        if r.status_code != 200:      # 429 등 — 이 멤버는 이번에는 건너뛴다
            return None
        return r.json().get("progress")
    except Exception:  # noqa: BLE001
        return None


def _member_ikey(m):
    """fow.lol ikey — 페이지 data-ikey 와 같은 '소환사명-지역' 소문자."""
    return (m["name"] + "-" + m["tag"]).lower()


def _page_sid(session, m, deadline=None):
    """캐시에 sid 가 없을 때 프로필 페이지에서 sid 만 읽는다."""
    try:
        h = _get(session, "/find/kr/" + urllib.parse.quote(m["name"] + "-" + m["tag"]),
                 timeout=8, deadline=deadline)
    except Exception:  # noqa: BLE001
        return None
    sm = re.search(r"data-sid=['\"](\d+)['\"]", h)
    return sm.group(1) if sm else None


def _renew_members(session, only=None, budget=RENEW_BUDGET, deadline=None):
    """새 전적을 받기 전에 멤버별로 fow.lol 갱신(renew)을 돌린다.

    only: 갱신할 멤버 key 목록. None 이면 전원 — 방금 끝난 판을 누가 냈는지 모를 때.
    요청은 RENEW_GAP 간격으로 하나씩 보내고, progress 가 100 이 아닌 멤버는 대기줄 끝에
    다시 세워(라운드로빈) 한 명이 전체 시간을 다 먹지 않게 한다. 전체 budget 초를 넘기면
    남은 멤버는 건너뛰고, 429·타임아웃 같은 실패는 결과에만 남기고 예외로 올리지 않는다
    (갱신이 안 되면 그냥 예전처럼 페이지를 읽는다 — refresh 가 죽지 않게).
    반환: {"ok": [key...], "skip": [...], "fail": [...]}
    """
    result = {"ok": [], "skip": [], "fail": []}
    cached = (_read_cache().get("members") or {})
    sids = {k: str(v.get("sid")) for k, v in cached.items() if v.get("sid")}
    # 이번 요청이 쓸 수 있는 끝 시각 — budget 과 deadline(있으면) 중 먼저 오는 쪽
    end = time.time() + max(0.5, budget)
    if deadline:
        end = min(end, deadline)
    if end - time.time() < 0.5:
        result["skip"] = [m["key"] for m in MEMBERS if only is None or m["key"] in only]
        return result
    queue = []
    for m in MEMBERS:
        if only is not None and m["key"] not in only:
            continue
        if time.time() >= end:
            result["skip"].append(m["key"])
            continue
        sid = sids.get(m["key"]) or _page_sid(session, m, deadline=end)
        if not sid:
            result["fail"].append(m["key"])
            continue
        queue.append({"m": m, "sid": sid, "tried": 0})

    waiting = []
    while queue and time.time() < end:
        for job in queue:
            if time.time() >= end:
                waiting.append(job)
                continue
            m = job["m"]
            job["tried"] += 1
            try:
                prog = _renew_once(session, _member_ikey(m), job["sid"], job["tried"],
                                   timeout=min(5.0, max(0.8, end - time.time())))
            except Exception:  # noqa: BLE001
                prog = None
            if prog is None:
                result["fail"].append(m["key"])       # 429·타임아웃 — 이번엔 이 멤버만 실패
            elif prog >= 100:
                result["fail" if prog == 999 else "ok"].append(m["key"])
            elif job["tried"] >= RENEW_TRIES:
                result["fail"].append(m["key"])
            else:
                waiting.append(job)                    # 아직 갱신 중 — 다음 라운드에 다시
        queue, waiting = waiting, []
        if queue and time.time() + RENEW_POLL < end:
            time.sleep(RENEW_POLL)
    for job in queue:
        result["skip"].append(job["m"]["key"])        # 시간이 모자라 끝까지 못 봄
    return result


# ---------------------------------------------------------------- page parsing
def parse_profile(h):
    out = {}
    m = re.search(r"<SPAN class='username'[^>]*>(.*?)</SPAN>", h, re.S | re.I)
    out["nick"] = _text(m.group(1)) if m else None
    m = re.search(r"레벨:\s*([\d,]+)", h) or re.search(r"Level:\s*([\d,]+)", h)
    out["level"] = int(m.group(1).replace(",", "")) if m else None
    m = re.search(r"//bz\.fow\.lol/profile/(\d+)\.png", h)
    out["icon"] = int(m.group(1)) if m else None
    m = re.search(r"최근 업데이트:\s*([^<]+)</DIV>", h)
    out["updated"] = _text(m.group(1)) if m else None
    m = re.search(r"data-sid='(\d+)'", h)
    out["sid"] = m.group(1) if m else None
    return out


def parse_ranks(h):
    ranks = {}
    boxes = re.split(r'<DIV class="league_box">', h)[1:3]
    for idx, box in enumerate(boxes):
        key = "flex" if ("자유" in box or "Flex" in box) else "solo"
        if idx == 1 and key == "solo" and "자유" not in box:
            key = "flex"
        r = {}
        m = re.search(r'class="kda_[a-f]">([A-Z]+)\s*([IVX]+)?\s*</span>', box)
        r["tier"] = (m.group(1) + " " + m.group(2)).strip() if m else None
        m = re.search(r">\s*(\d+)\s*LP<", box)
        r["lp"] = int(m.group(1)) if m else None
        m = re.search(r"(\d+)전\s*(\d+)승\s*(\d+)패\(\s*([\d.]+)%\s*\)", box)
        if m:
            r["games"], r["wins"], r["losses"], r["winrate"] = (
                int(m.group(1)), int(m.group(2)), int(m.group(3)), round(float(m.group(4)), 1))
        if r.get("games") or r.get("tier"):
            ranks[key] = r
    return ranks


def parse_games(h):
    blocks = re.split(r'<div class="game (win|loss|draw)">', h)
    games = []
    for i in range(1, len(blocks) - 1, 2):
        res, body = blocks[i], blocks[i + 1]
        g = {"win": res == "win", "draw": res == "draw"}
        m = re.search(r'data-game-id="(\d+)"', body)
        g["id"] = m.group(1) if m else None
        m = re.search(r"champ/(\d+)_64\.png[^>]*alt=['\"]([^'\"]*)['\"]", body)
        if m:
            g["champ_id"], g["champ"] = int(m.group(1)), html.unescape(m.group(2))
        m = re.search(r"data-queue-id=\"(\d+)\"", body)
        g["qid"] = int(m.group(1)) if m else None
        m = re.search(r"<hr>\s*([^<]+?)\s*</div>", body)
        q = _text(m.group(1)) if m else None
        g["queue"] = QUEUE_MAP.get(q, q)
        m = re.search(r"class='kda_[a-f]'>(Perfect|[\d.]+)<", body)
        g["kda"] = m.group(1) if m else None
        m = re.search(r'class="k_string">(\d+)</SPAN>\s*/\s*<SPAN class="d_string">(\d+)</SPAN>\s*/\s*'
                      r'<SPAN class="a_string">(\d+)</SPAN>', body)
        if m:
            g["k"], g["d"], g["a"] = int(m.group(1)), int(m.group(2)), int(m.group(3))
        m = re.search(r"idiv f13'[^>]*>\s*([\d.]+)%", body)
        g["kp"] = _num(m.group(1)) if m else None
        m = re.search(r"<b>\s*CS\s*(\d+)\s*\(\s*([\d.]+)\s*\)", body)
        if m:
            g["cs"], g["csmin"] = int(m.group(1)), float(m.group(2))
        # 골드 — '<b>CS 40 (1)</b>골드 11,158' 순서로 붙어 온다 (아이템 툴팁의 '골드 9'와 헷갈리지 않게 CS 뒤만 본다)
        m = re.search(r"<b>\s*CS[^<]*</b>\s*골드\s*([\d,]+)", body)
        g["gold"] = int(m.group(1).replace(",", "")) if m else None
        # 시야 점수 — '시야 151 / 제어 와드 구매 10' 의 툴팁 안에 점수가 그대로 있다
        m = re.search(r'tipsy="시야 점수\s*(\d+)', body)
        g["vision"] = int(m.group(1)) if m else None
        m = re.search(r"제어 와드 구매\s*(\d+)", body)
        g["cw"] = int(m.group(1)) if m else None
        m = re.search(r"<div>(더블 킬|트리플 킬|쿼드라 킬|펜타 킬|Double Kill|Triple Kill|"
                      r"Quadra Kill|Penta Kill)</div>", body)
        g["multi"] = m.group(1) if m else None
        m = re.search(r"<div>(\d+)분\s*(\d+)초</div>", body)
        g["mins"] = round(int(m.group(1)) + int(m.group(2)) / 60, 1) if m else None
        m = re.search(r"tipsy='(\d{4})\.\s*(\d+)\.\s*(\d+)\.\s*(오전|오후)?\s*(\d+):(\d+):(\d+)<br>", body)
        if m:
            y, mo, d, ampm, hh, mm, ss = m.groups()
            hh = int(hh)
            if ampm == "오후" and hh < 12:
                hh += 12
            if ampm == "오전" and hh == 12:
                hh = 0
            g["ts"] = f"{y}-{int(mo):02d}-{int(d):02d} {hh:02d}:{mm}:{ss}"
            g["when"] = f"{int(mo)}/{int(d)} {hh:02d}:{mm}"
        else:
            g["ts"] = None
            g["when"] = None
        m = re.search(r"tipsy='[^']*'>([^<]{1,12}전)</SPAN>", body)
        g["ago"] = m.group(1).strip() if m else None
        games.append(g)
    return games


def parse_champs(h, limit=10):
    start = h.find("챔피언(S16)")
    if start < 0:
        return []
    seg = h[start:]
    end = seg.find("</TABLE>")
    seg = seg[:end if end > 0 else 20000]
    rows = []
    for tr in re.split(r"<TR class='center champ_stat'", seg)[1:]:
        m = re.search(r"alt=['\"]([^'\"]+)['\"]", tr)
        if not m:
            continue
        cid = re.search(r"champ/(\d+)_\d+\.png", tr)
        vals = [_text(t) for t in re.findall(r"<TD[^>]*>(.*?)</TD>", tr, re.S)][1:]
        try:
            row = {"champ": html.unescape(m.group(1)), "games": int(vals[0]),
                   "winrate": _num(vals[1]), "kda": vals[2], "cs": _num(vals[6])}
            if cid:
                row["cid"] = int(cid.group(1))
            if len(vals) > 12:
                row["wins"] = int(vals[11])
                row["losses"] = int(vals[12])
        except Exception:  # noqa: BLE001
            continue
        if row.get("wins") is None and row.get("winrate") is not None:
            row["wins"] = round(row["games"] * row["winrate"] / 100)
            row["losses"] = row["games"] - row["wins"]
        rows.append(row)
        if len(rows) >= limit:
            break
    return rows


def parse_duos(h):
    rows = []
    for m in re.finditer(
            r"summoner_link[^>]*>([^<]+)<SPAN class='tag'>#([^<]+)</SPAN></A>\s*</DIV>"
            r"\s*<DIV[^>]*>\s*<SPAN[^>]*>(\d+)</SPAN>\s*</DIV>"
            r"\s*<DIV[^>]*>\s*<SPAN[^>]*>(\d+)</SPAN>\s*</DIV>"
            r"\s*<DIV[^>]*>\s*<SPAN[^>]*>(\d+)</SPAN>\s*</DIV>"
            r"\s*<DIV[^>]*>\s*<SPAN[^>]*>(\d+)%</SPAN>", h):
        rows.append({"name": html.unescape(m.group(1)).strip(), "tag": m.group(2),
                     "games": int(m.group(3)), "wins": int(m.group(4)),
                     "losses": int(m.group(5)), "winrate": int(m.group(6))})
    return rows


def parse_detail(h):
    blocks = re.split(r'<div class="gamedetail_summoner (team_\d+)([^"]*)">', h)
    players = []
    for i in range(1, len(blocks) - 2, 3):
        team, extra, body = blocks[i], blocks[i + 1], blocks[i + 2]
        p = {"team": team, "me": "itsme" in extra}
        m = re.search(r"tier_rank_box tier_(\w+)'>([A-Za-z0-9]+)<", body)
        p["tier"] = m.group(2) if m else None
        m = re.search(r"champ/(\d+)_64\.png[^>]*alt='([^']*)'", body)
        if m:
            p["champ_id"], p["champ"] = int(m.group(1)), html.unescape(m.group(2))
        m = re.findall(r"spell/(\d+)\.png", body)
        p["spells"] = [int(x) for x in m[:2]]
        m = re.findall(r"items3/(\d+)\.png", body)
        p["items"] = [int(x) for x in m[:7]]

        m = re.search(r'summoner_link"[^>]*>([^<]+)<SPAN class=.tag.>#([^<]+)</SPAN>', body)
        if m:
            p["name"], p["tag"] = html.unescape(m.group(1)).strip(), m.group(2)
        m = re.search(r"class='kda_[a-f]'>(Perfect|[\d.]+)<", body)
        p["kda"] = m.group(1) if m else None
        m = re.search(r'class="k_string">(\d+)</SPAN>\s*/\s*<SPAN class="d_string">(\d+)</SPAN>\s*/\s*'
                      r'<SPAN class="a_string">(\d+)</SPAN>', body)
        if m:
            p["k"], p["d"], p["a"] = int(m.group(1)), int(m.group(2)), int(m.group(3))
        m = re.search(r'<div><div class="tipsy_live"[^>]*>(\d+)%</div></div>', body)
        p["kp"] = int(m.group(1)) if m else None
        m = re.search(r"<b>CS (\d+) \(([\d.]+)\)</b>\s*골드\s*([\d,]+)", body)
        if m:
            p["cs"], p["csmin"] = int(m.group(1)), float(m.group(2))
            p["gold"] = int(m.group(3).replace(",", ""))
        else:
            m = re.search(r"<b>CS (\d+) \(([\d.]+)\)</b>", body)
            if m:
                p["cs"], p["csmin"] = int(m.group(1)), float(m.group(2))
        m = re.search(r"</TABLE>\">([\d,]+)<DIV class='p_bar'>", body)
        p["dmg"] = int(m.group(1).replace(",", "")) if m else None
        m = re.search(r">\s*(\d+)/(\d+)<br/>\s*([+-]?\d+)/([+-]?\d+)", body)
        if m:
            p["vision"], p["cw"] = int(m.group(1)), int(m.group(2))
            p["wp"], p["wk"] = int(m.group(3)), abs(int(m.group(4)))
        players.append(p)
    return players


# ---------------------------------------------------------------- gathering
def _rating(p, win, team_dmg):
    kda = ((p.get("k") or 0) + (p.get("a") or 0)) / max(1, p.get("d") or 0)
    if p.get("kda") == "Perfect":
        kda = max(kda, 8.0)
    kda_s = min(kda / (kda + 3.0), 1.0) if kda else 0.0
    share = (p.get("dmg") or 0) / team_dmg if team_dmg else 0.0
    dmg_s = min(share / 0.32, 1.0)
    vis_s = min((p.get("vision") or 0) / 90.0, 1.0)
    d_s = 1 - min((p.get("d") or 0) / 11.0, 1.0)
    return round(25 * (1 if win else 0) + 25 * kda_s + 15 * ((p.get("kp") or 0) / 100.0)
                 + 20 * dmg_s + 10 * vis_s + 5 * d_s, 1)


def _summary(games):
    played = [g for g in games if not g.get("draw")]
    wins = sum(1 for g in played if g["win"])
    n = len(played) or 1
    kda = [(g["k"] + g["a"]) / max(1, g["d"]) for g in played if g.get("k") is not None]
    return {"games": len(played), "wins": wins, "losses": len(played) - wins,
            "winrate": round(100 * wins / n, 1),
            "kda": round(sum(kda) / len(kda), 2) if kda else None}


def fetch_member(session, member, deadline=None):
    path = "/find/kr/" + urllib.parse.quote(member["name"] + "-" + member["tag"])
    h = _get(session, path, deadline=deadline)
    prof = parse_profile(h)
    games = [g for g in parse_games(h) if g.get("id")]
    return {"key": member["key"], "sid": prof.get("sid"), "ranks": parse_ranks(h),
            "level": prof.get("level"), "updated": prof.get("updated"),
            "summary": _summary(games), "games": games,
            "champs": parse_champs(h), "duos": parse_duos(h)[:4]}


def _grab_detail(session, gid, sid, deadline=None):
    try:
        h = _get(session, f"/api/gamedetail?gid={gid}&sid={sid}&region=kr&tab=overview",
                 timeout=8, deadline=deadline)
        players = parse_detail(h)
        return {"players": players} if players else {"fail": "empty"}
    except Exception as e:  # noqa: BLE001
        return {"fail": type(e).__name__}


def build_data(session, detail_deadline=None, deadline=None):
    """9계정 전적 페이지를 병렬로 받아 members·squad 를 만든다.

    deadline(epoch)이 있으면 그 시각까지만 기다리고, 끝까지 못 받은 계정은 캐시 값으로 채운다
    — 느린 요청 하나 때문에 백엔드 한도(10초)를 넘기지 않게. 늦은 스레드는 기다리지 않는다.
    """
    import requests
    session = session or requests.Session()
    cache = _read_cache()
    fetched = {}
    errors = []
    end = deadline or (time.time() + DETAIL_DEADLINE + 3.0)
    pool = ThreadPoolExecutor(max_workers=6)
    try:
        futs = {pool.submit(fetch_member, session, m, end): m for m in MEMBERS}
        try:
            for fut in as_completed(futs, timeout=max(0.3, end - time.time())):
                m = futs[fut]
                try:
                    fetched[m["key"]] = fut.result()
                except CancelledError:
                    continue                      # 시간이 모자라 취소된 요청 — 캐시로 채운다
                except Exception:  # noqa: BLE001
                    errors.append(m["name"])
                    akey = (cache.get("members") or {}).get(m["key"])
                    if akey:
                        fetched[m["key"]] = akey
        except FuturesTimeoutError:
            pass                                  # 남은 계정은 기다리지 않는다
    finally:
        pool.shutdown(wait=False, cancel_futures=True)
    for m in MEMBERS:
        if m["key"] in fetched:
            continue
        akey = (cache.get("members") or {}).get(m["key"])
        if akey:
            fetched[m["key"]] = akey              # 끝까지 못 본 계정은 지난 값으로
        elif m["name"] not in errors:
            errors.append(m["name"])

    members = {}
    for m in MEMBERS:
        md = fetched.get(m["key"])
        if not md:
            continue
        md = dict(md)
        md.update({"real": m["real"], "name": m["name"], "tag": m["tag"]})
        members[m["key"]] = md

    details = dict(cache.get("details") or {})
    squad = _squad(members, details, session, detail_deadline=detail_deadline)
    data = {"fetched_at": time.strftime("%Y-%m-%d %H:%M", time.localtime()),
            "members": members, "order": [m["key"] for m in MEMBERS],
            "squad": squad, "errors": errors}
    data["version"] = _version(members, squad)
    return data, details


def _version(members, squad):
    blob = json.dumps({"m": members, "s": squad}, ensure_ascii=False, sort_keys=True)
    return hashlib.sha1(blob.encode()).hexdigest()[:12]


# ---------------------------------------------------------------- 한줄평
MEMBER_REAL = {m["key"]: m["real"] for m in MEMBERS}


def _pick(seed, options):
    """같은 판이면 항상 같은 문장이 나오고, 판마다는 다른 문장이 나오게."""
    return options[seed % len(options)]


def _who(p):
    return MEMBER_REAL.get(p.get("who")) or p.get("name") or "어느 멤버"


def _kdastr(p):
    return "%d/%d/%d" % (p.get("k") or 0, p.get("d") or 0, p.get("a") or 0)


def _gold_diff(allies, enemies):
    """양 팀 골드 합의 차이(우리 - 상대). 한쪽이라도 골드가 없으면 None."""
    ga = sum((p.get("gold") or 0) for p in (allies or []))
    ge = sum((p.get("gold") or 0) for p in (enemies or []))
    return (ga - ge) if (ga and ge) else None


def _gold_txt(v):
    """골드 차이를 8.2K / 12K 처럼."""
    if v is None:
        return None
    a = abs(v) / 1000.0
    return "%.1fK" % a if a < 10 else "%dK" % int(round(a))


def _one_liner(gid, win, mins, allies, enemies):
    """그 판의 실제 기록(경기 시간·킬 스코어·골드 차·딜·시야)만 보고 쓰는 한줄평.

    특정 멤버를 주인공으로 세우지 않는다 — 팀 수치와, 필요하면 그 판의 챔피언으로만 적는다.
    (예전 문구는 '이병찬 딜 26%'처럼 한 사람이 늘 주어로 나와서 판 내용이 안 보였다.)
    수치가 없는 분기는 타지 않는다.
    반환: (comment, kind) / kind = carry·bash·team·fight·vision·meh"""
    allies = [p for p in (allies or []) if isinstance(p, dict)]
    enemies = [p for p in (enemies or []) if isinstance(p, dict)]
    mem = [p for p in allies if p.get("who")]
    if not mem:
        return None, None
    room = len({PERSON_OF.get(p["who"], p["who"]) for p in mem})   # 방 인원은 계정이 아니라 사람 수
    ak = sum((p.get("k") or 0) for p in allies)
    ad = sum((p.get("d") or 0) for p in allies)
    total = ak + ad
    diff = ak - ad
    dur = int(round(mins)) if mins else None
    dur_s = ("%d분 " % dur) if dur else ""
    res = "승리" if win else "패배"
    gd = _gold_diff(allies, enemies)
    gds = _gold_txt(gd)
    gold_tail = ""
    if gd is not None and abs(gd) >= 5000:
        gold_tail = "골드 %s%s" % ("+" if gd > 0 else "-", gds)
    try:
        seed = int(gid) % 9973
    except Exception:  # noqa: BLE001
        seed = sum(ord(c) for c in str(gid))

    def ch(p):
        return (p or {}).get("champ") or "?"

    # 그 판에서 실제로 1위인 지표들 (사람이 아니라 챔피언으로 부른다)
    dmax = max(allies, key=lambda p: (p.get("dshare") or 0, p.get("dmg") or 0))
    kmax = max(allies, key=lambda p: (p.get("k") or 0, p.get("rate") or 0))
    fmax = max(mem, key=lambda p: (p.get("d") or 0, -(p.get("vision") or 0)))
    vmax = max(mem, key=lambda p: ((p.get("vision") or 0), p.get("kp") or 0))
    ekill = max(enemies, key=lambda p: (p.get("k") or 0, p.get("rate") or 0)) if enemies else None
    dsh = dmax.get("dshare") or 0
    ktop = kmax.get("k") or 0

    # 0) 다시하기·조기 종료 — 수치가 의미 없는 판
    if (dur is not None and dur <= 3) or total <= 1:
        return "%s다시하기로 끝난 판 — %d:%d, 볼 내용이 없음" % (dur_s, ak, ad), "meh"

    # 1) 22분 안에 끝난 압승
    if win and dur and dur <= 22 and diff >= 12:
        return _pick(seed, [
            "%d분 %d:%d 압승 — 킬 차 %d%s" % (dur, ak, ad, diff, ("·" + gold_tail) if gold_tail else ""),
            "%d분 컷 %d:%d 승리, 상대 본진에 남은 게 없던 판" % (dur, ak, ad),
        ]), "team"

    # 2) 40분 넘긴 장기전
    if dur and dur >= 40:
        if total >= 100:
            return "%d분 혈전 총 %d킬 — 끝나고 다들 말이 없던 판" % (dur, total), "fight"
        if total >= 60:
            return _pick(seed, [
                "%d분 장기전 %d:%d %s, 막판 한타에서 방향이 갈림" % (dur, ak, ad, res),
                "%d분 붙은 끝에 %d:%d %s — 체력전 끝에 갈린 판" % (dur, ak, ad, res),
            ]), "fight"
        return _pick(seed, [
            "%d분 운영전 %d:%d %s, 킬은 %d개뿐" % (dur, ak, ad, res, total),
            "%d분 조용한 판 %d:%d %s, 한타 한 번이 전부였음" % (dur, ak, ad, res),
        ]), "meh"

    # 3) 한 끗 접전
    if dur and dur >= 26 and abs(diff) <= 3 and total >= 30:
        return _pick(seed, [
            "%d분 %d:%d 접전 — 마지막 한타까지 결과를 모른 판" % (dur, ak, ad),
            "%d분 %d:%d, 겨우 %d킬 차 — 심장 두 개 태운 판" % (dur, ak, ad, abs(diff)),
        ]), "fight"

    # 4) 우리 방 다인큐 압살
    if win and room >= 4 and diff >= 10:
        return _pick(seed, [
            "불무중 %d인방 %d:%d 압승, 상대는 팀게임이 안 됐음" % (room, ak, ad),
            "%d인방 %d:%d 승리 — 조합이 그대로 굳힌 판" % (room, ak, ad),
        ]), "team"

    # 5) 딜 캐리 — 그 판 딜 1위가 압도적
    if win and dsh >= 30 and (dmax.get("kp") or 0) >= 55:
        return _pick(seed, [
            "%s딜 %d%% 넣은 %s 앞세워 %d:%d %s" % (dur_s, dsh, ch(dmax), ak, ad, res),
            "%s %s 딜 %d%%·킬관여 %d%% — 판의 중심은 이쪽" % (
                ch(dmax), _kdastr(dmax), dsh, dmax.get("kp") or 0),
        ]), "carry"

    # 6) 고데스 + 저시야
    fd, fv = fmax.get("d") or 0, fmax.get("vision") or 0
    if fd >= 7 and fv <= 22:
        if win:
            return "%s %d데스·시야 %d — 이겨도 흑백 화면을 자주 봄" % (ch(fmax), fd, fv), "bash"
        return "%s %d데스·시야 %d — 시야 없이 싸운 대가" % (ch(fmax), fd, fv), "bash"

    # 7) 상대 에이스에게 터진 판
    if (not win) and ekill and (ekill.get("k") or 0) >= 9 \
            and (ekill.get("k") or 0) >= ktop + 3:
        return _pick(seed, [
            "상대 %s %s — 막을 사람이 없었던 판" % (ch(ekill), _kdastr(ekill)),
            "상대 %s %s에 판이 기울었음, 우리 킬은 %d개" % (ch(ekill), _kdastr(ekill), ak),
        ]), "fight"

    # 8) 시야·킬관여 공신
    if win and (vmax.get("vision") or 0) >= 50 and (vmax.get("kp") or 0) >= 55 and dsh <= 18:
        return "%s 시야 %d·킬관여 %d%% — 딜은 양보하고 판은 가져감" % (
            ch(vmax), vmax.get("vision") or 0, vmax.get("kp") or 0), "vision"

    # 9) 무데스
    zero = [p for p in allies if (p.get("d") or 0) == 0
            and ((p.get("k") or 0) + (p.get("a") or 0)) >= 8]
    if zero:
        z = max(zero, key=lambda p: (p.get("rate") or 0))
        return "%s %s 무데스, 끝까지 살아 있던 판" % (ch(z), _kdastr(z)), "carry"

    # 10) 골드로 갈린 판 (킬은 비슷한데 골드 차가 크게 벌어진 경우)
    if gd is not None and abs(gd) >= 8000:
        if win and gd > 0:
            return "%s%d:%d 승리 — 골드 +%s로 벌린 판" % (dur_s, ak, ad, gds), "team"
        if win:
            return "%s%d:%d 승리 — 골드 -%s 뒤집은 판" % (dur_s, ak, ad, gds), "fight"
        if gd < 0:
            return "%s%d:%d 패배 — 골드 -%s, 격차 그대로" % (dur_s, ak, ad, gds), "meh"
        return "%s%d:%d 패배 — 골드 +%s 앞서고도 진 판" % (dur_s, ak, ad, gds), "bash"

    # 11) 기본 — 팀 수치와 그 판 1위 지표만 (사람 이름 없이)
    lead = ("딜 1위 %s %d%%" % (ch(dmax), dsh)) if dsh else ("킬 1위 %s %d개" % (ch(kmax), ktop))
    if dsh and ch(dmax) == "?":
        lead = "딜 1위 %d%%" % dsh
    score = "%s%d:%d %s" % (dur_s, ak, ad, res)
    if win:
        opts = ["%s — 킬 차 %d, %s" % (score, diff, lead),
                "%s — %s, 킬 차 %d" % (score, lead, diff)]
        if gold_tail:
            opts.append("%s — %s, %s" % (score, gold_tail, lead))
    else:
        opts = ["%s — 킬 차 %d, %s" % (score, diff, lead),
                "%s — %s로는 모자랐음" % (score, lead)]
        if gd is not None and gd < 0 and abs(gd) >= 3000:
            opts.append("%s — 골드 -%s, 킬 차 %d" % (score, gds, diff))
    return _pick(seed, opts), "meh"

def _rating(p, win, team_dmg):
    kda = ((p.get("k") or 0) + (p.get("a") or 0)) / max(1, p.get("d") or 0)
    if p.get("kda") == "Perfect":
        kda = max(kda, 8.0)
    kda_s = min(kda / (kda + 3.0), 1.0) if kda else 0.0
    share = (p.get("dmg") or 0) / team_dmg if team_dmg else 0.0
    dmg_s = min(share / 0.32, 1.0)
    vis_s = min((p.get("vision") or 0) / 90.0, 1.0)
    d_s = 1 - min((p.get("d") or 0) / 11.0, 1.0)
    return round(25 * (1 if win else 0) + 25 * kda_s + 15 * ((p.get("kp") or 0) / 100.0)
                 + 20 * dmg_s + 10 * vis_s + 5 * d_s, 1)


def _summary(games):
    played = [g for g in games if not g.get("draw")]
    wins = sum(1 for g in played if g["win"])
    n = len(played) or 1
    kda = [(g["k"] + g["a"]) / max(1, g["d"]) for g in played if g.get("k") is not None]
    return {"games": len(played), "wins": wins, "losses": len(played) - wins,
            "winrate": round(100 * wins / n, 1),
            "kda": round(sum(kda) / len(kda), 2) if kda else None}


def fetch_member(session, member, deadline=None):
    path = "/find/kr/" + urllib.parse.quote(member["name"] + "-" + member["tag"])
    h = _get(session, path, deadline=deadline)
    prof = parse_profile(h)
    games = [g for g in parse_games(h) if g.get("id")]
    return {"key": member["key"], "sid": prof.get("sid"), "ranks": parse_ranks(h),
            "level": prof.get("level"), "updated": prof.get("updated"),
            "summary": _summary(games), "games": games,
            "champs": parse_champs(h), "duos": parse_duos(h)[:4]}


def _grab_detail(session, gid, sid, deadline=None):
    try:
        h = _get(session, f"/api/gamedetail?gid={gid}&sid={sid}&region=kr&tab=overview",
                 timeout=8, deadline=deadline)
        players = parse_detail(h)
        return {"players": players} if players else {"fail": "empty"}
    except Exception as e:  # noqa: BLE001
        return {"fail": type(e).__name__}


def _version(members, squad):
    blob = json.dumps({"m": members, "s": squad}, ensure_ascii=False, sort_keys=True)
    return hashlib.sha1(blob.encode()).hexdigest()[:12]


# ---------------------------------------------------------------- 한줄평
MEMBER_REAL = {m["key"]: m["real"] for m in MEMBERS}


def _pick(seed, options):
    """같은 판이면 항상 같은 문장이 나오고, 판마다는 다른 문장이 나오게."""
    return options[seed % len(options)]


def _who(p):
    return MEMBER_REAL.get(p.get("who")) or p.get("name") or "어느 멤버"


# ---------------------------------------------------------------- 누적 저장소
def _read_history():
    """DATA_DIR/squad_history.json — 같은 팀 2명 이상이 함께 뛴 경기의 영구 누적.
    반환: (gid→경기, gid→상세 재시도 횟수)"""
    try:
        with open(HISTORY_PATH, encoding="utf-8") as f:
            raw = json.load(f)
    except Exception:  # noqa: BLE001
        return {}, {}
    if not isinstance(raw, dict):
        return {}, {}
    games = raw.get("games") if isinstance(raw.get("games"), dict) else {}
    tries = raw.get("tries") if isinstance(raw.get("tries"), dict) else {}
    return games, tries


def _write_history(games, tries):
    """지금 파일에 있는 것과 병합해 쓴다 (요청이 겹쳐도 다른 판의 기록을 지우지 않게)."""
    disk_games, disk_tries = _read_history()
    disk_games.update(games)
    disk_tries.update(tries)
    tmp = HISTORY_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump({"_v": DETAIL_VERSION, "games": disk_games, "tries": disk_tries},
                  f, ensure_ascii=False)
    os.replace(tmp, HISTORY_PATH)


def _day_of(ts):
    return (ts or "")[:10]


def _detail_missing(details, gid):
    d = details.get(gid) or {}
    return not d.get("players") or d.get("v") != DETAIL_VERSION


def _fill_details(session, members, details, games, retries=1, deadline=DETAIL_DEADLINE):
    """상세를 받아 details 캐시를 채운다. 오늘 판은 재시도, 지난 판은 한 번씩.
    deadline(초)을 넘기면 남은 요청은 버리고 지금까지 받은 것만 쓴다(요청 한도 10초).
    반환: (받은 gid, 실제로 실패한 gid) — 시간이 모자라 못 보낸 판은 실패로 세지 않는다."""
    if not games or session is None:
        return set(), set()
    end = max(0.2, time.time() + deadline)

    def job(g):
        sid = (members.get((g.get("members") or [None])[0]) or {}).get("sid")
        if not sid:
            return g["id"], None
        for attempt in range(retries):
            _throttle()
            res = _grab_detail(session, g["id"], sid, deadline=end)
            if (res or {}).get("players"):
                res["v"] = DETAIL_VERSION
                return g["id"], res
            if attempt + 1 < retries:
                time.sleep(0.7)
        return g["id"], None

    filled, failed = set(), set()
    pool = ThreadPoolExecutor(max_workers=4)
    try:
        futs = [pool.submit(job, g) for g in games]
        try:
            for fut in as_completed(futs, timeout=max(0.2, end - time.time())):
                gid, res = fut.result()
                if res is not None:
                    details[gid] = res
                    filled.add(gid)
                else:
                    failed.add(gid)
        except FuturesTimeoutError:
            pass
    finally:
        pool.shutdown(wait=False, cancel_futures=True)
    return filled, failed


def _rows_for(players, team, win, with_lane=False):
    """한 팀 로스터를 화면에 실을 행으로. 평점은 판마다 계산한다.
    with_lane=True 면 상세의 진영 5칸 순서를 실제 라인(탑·정글·미드·원딜·서폿)으로 적어 둔다
    — 누적 기록에 pos 로 남겨 필승조합 탭이 라인별 승률을 셀 수 있게 한다."""
    plist = [p for p in players if p["team"] == team]
    team_dmg = sum((p.get("dmg") or 0) for p in plist) or 1
    rows = []
    for idx, p in enumerate(plist):
        mk = MEMBER_BY_FULL.get(f"{p.get('name')}#{p.get('tag')}".lower())
        share = round(100 * (p.get("dmg") or 0) / team_dmg)
        rows.append({"name": p.get("name"), "tag": p.get("tag"), "who": mk,
                     "person": PERSON_OF.get(mk) if mk else None,
                     "cid": p.get("champ_id"), "champ": p.get("champ"),
                     "k": p.get("k"), "d": p.get("d"), "a": p.get("a"), "kda": p.get("kda"),
                     "kp": p.get("kp"), "dshare": share, "csmin": p.get("csmin"),
                     "vision": p.get("vision"), "cw": p.get("cw"),
                     "rate": _rating(p, win, team_dmg),
                     "dmg": p.get("dmg"), "gold": p.get("gold"), "cs": p.get("cs"),
                     "spells": p.get("spells") or [], "items": p.get("items") or [],
                     "wp": p.get("wp"), "wk": p.get("wk"), "tier": p.get("tier")})
        if with_lane and len(plist) == 5 and idx < len(LANE_NAMES):
            rows[-1]["pos"] = LANE_NAMES[idx]
    rows.sort(key=lambda r: -r["rate"])
    return rows


def _lane_sorted_rows(rows):
    """5인 로스터가 탑·정글·미드·원딜·서폿을 하나씩 다 갖고 있으면 그 순서로 정렬한다.
    라인이 없거나(칼바람 등)·5인이 아니면 기존 순서(평점순) 그대로 — 라인별 맞대결 비교의 기준."""
    rows = list(rows or [])
    if len(rows) != 5:
        return rows
    pos = [r.get("pos") for r in rows]
    if len(set(pos)) == 5 and all(p in LANE_INDEX for p in pos):
        rows.sort(key=lambda r: LANE_INDEX[r["pos"]])
    return rows


def _apply_lanes_from_players(game, players):
    """상세 players(진영별 5칸 = 탑·정글·미드·원딜·서폿 순서)로 경기 기록의 빈 pos 를 채운다.
    예전에 적 팀에 pos 없이 쌓인 기록·기존 누적 기록을 보정할 때 쓴다. 바뀐 게 있으면 True."""
    if not _has_lanes(game.get("queue")):
        return False
    teams = {}
    for p in players or []:
        teams.setdefault(p.get("team"), []).append(p)
    pos_by_full = {}
    for plist in teams.values():
        if len(plist) != 5:
            continue
        for i, p in enumerate(plist):
            key = ((p.get("name") or "").strip().lower(), (p.get("tag") or "").strip().lower())
            if key[0] and i < len(LANE_NAMES):
                pos_by_full[key] = (LANE_NAMES[i], p.get("tier"))
    if not pos_by_full:
        return False
    changed = False
    for side in ("allies", "enemies"):
        rows = game.get(side) or []
        if len(rows) != 5:
            continue
        for r in rows:
            key = ((r.get("name") or "").strip().lower(), (r.get("tag") or "").strip().lower())
            hit = pos_by_full.get(key)
            if not hit:
                continue
            pos, tier = hit
            if r.get("pos") != pos:
                r["pos"] = pos
                changed = True
            if tier and r.get("tier") != tier:
                r["tier"] = tier
                changed = True
    return changed


def _repair_lanes(history, details):
    """누적 기록 전체에 빈 라인 정보를 상세에서 채워 넣는다 (매 빌드마다 — 바뀐 판만 기록)."""
    changed = False
    for gid, g in (history or {}).items():
        players = ((details or {}).get(gid) or {}).get("players") or []
        if players and _apply_lanes_from_players(g, players):
            changed = True
    return changed


def _game_from_detail(g, players, ver=DETAIL_VERSION):
    """상세 players → 보드·누적에 실을 경기 한 판.
    같은 팀에 우리 방 2명 이상일 때만 돌려주고, 아니면 None (1명 혼자 뛴 판은 기록하지 않는다).
    ver은 상세 형식 버전 — 예전 형식으로 만든 기록은 나중에 다시 받아 채운다."""
    ally_team = next((p["team"] for p in players if p.get("me")), players[0]["team"])
    enemy_team = next((t for t in {p["team"] for p in players} if t != ally_team), None)
    lane_mode = _has_lanes(g.get("queue"))
    rows = _rows_for(players, ally_team, g["win"], with_lane=lane_mode)
    mem = [r["who"] for r in rows if r.get("who")]
    if len({PERSON_OF.get(k, k) for k in mem}) < 2:
        return None
    enemy_rows = _rows_for(players, enemy_team, not g["win"], with_lane=lane_mode) if enemy_team else []
    comment, kind = _one_liner(g["id"], g["win"], g.get("mins"), rows, enemy_rows)
    return {"id": g["id"], "day": _day_of(g.get("ts")), "ts": g.get("ts"),
            "when": g.get("when"), "queue": g.get("queue"), "mins": g.get("mins"),
            "win": g["win"], "allies": rows, "enemies": enemy_rows,
            "comment": comment, "ckind": kind, "members": mem, "v": ver, "cv": COMMENT_VERSION}


def _daily_awards(hist):
    """누적된 함께한 경기 전체(squad_history.json)를 날짜별로 묶어 MVP·범인왕을 센다.

    그날 함께 뛴 경기의 멤버별 평균 평점 1등은 MVP, 꼴찌는 범인왕.
    같은 팀 2명 이상이 뛴 날만 세고, 점수가 똑같은 날은 가르지 않는다.
    """
    by_day = {}
    for g in hist or []:
        day = g.get("day") or _day_of(g.get("ts"))
        if not day:
            continue
        for r in g.get("allies") or []:
            who = r.get("who")
            if not who:
                continue
            s = by_day.setdefault(day, {}).setdefault(who, {"sum": 0.0, "n": 0})
            s["sum"] += r.get("rate") or 0
            s["n"] += 1

    mvp = {m["key"]: 0 for m in MEMBERS}
    worst = {m["key"]: 0 for m in MEMBERS}
    days = []
    for day in sorted(by_day):
        rows = [{"who": k, "avg": v["sum"] / v["n"]} for k, v in by_day[day].items() if v["n"]]
        if len(rows) < 2:
            continue
        rows.sort(key=lambda r: (-r["avg"], r["who"]))
        if rows[0]["avg"] - rows[-1]["avg"] < 0.01:
            continue  # 점수가 똑같은 날은 가르지 않는다
        mvp[rows[0]["who"]] += 1
        worst[rows[-1]["who"]] += 1
        days.append(day)

    return {"days": len(days),
            "from": days[0] if days else None, "to": days[-1] if days else None,
            "rows": [{"key": m["key"], "real": m["real"], "name": m["name"], "tag": m["tag"],
                      "mvp": mvp[m["key"]], "worst": worst[m["key"]]} for m in MEMBERS]}


def _streak(hist, day=None):
    """오늘(KST) 함께한 2인+ 경기만 시간 내림차순으로 훑어 지금 이어지는 연속 승/패를 센다.
    오늘 판만 세야 '오늘 1승 0패'인데 지난 날 승리까지 붙어 '2연승'으로 보이는 일이 없다.
    무승부는 흐름을 끊지 않고 건너뛴다.
    반환: {"kind": "win"|"loss", "count": N} — 오늘 기록이 없으면 None."""
    day = day or today_kst()
    today_games = [g for g in (hist or []) if (g.get("day") or _day_of(g.get("ts"))) == day]
    ordered = sorted(today_games, key=lambda g: (g.get("ts") or ""), reverse=True)
    kind, count = None, 0
    for g in ordered:
        if g.get("draw"):
            continue
        win = bool(g.get("win"))
        if kind is None:
            kind = win
        elif win != kind:
            break
        count += 1
    if kind is None:
        return None
    return {"kind": "win" if kind else "loss", "count": count}


def _nemesis(hist, min_games=3, fallback=2):
    """누적 저장소(squad_history.json) 전체에서 **우리 방을 가장 자주 이긴 상대 챔피언** 순위.

    - 한 판(같은 gid)에 같은 챔피언이 적 팀에 두 번 나와도 1회로 센다.
    - 최소 min_games 판 이상 만난 챔피언 중 우리 팀 승률이 가장 낮고, 패배가 많은 순.
      (승률 → 패배 수 → 만남 판수 → 상대 평균 KDA → 이름 순으로 가른다)
    - min_games 판짜리가 3개 미만이면 fallback 판부터로 보완한다.
    반환: [{"cid", "name", "games", "wins", "losses", "winrate"}, ...] — 승률 낮은 순.
    """
    tally = {}
    for g in hist or []:
        if g.get("draw"):
            continue                     # 무승부는 승패 어느 쪽에도 세지 않는다
        win = bool(g.get("win"))
        seen = set()
        for p in g.get("enemies") or []:
            name = p.get("champ")
            if not name:
                continue
            key = p.get("cid") if p.get("cid") is not None else "n:" + str(name)
            if key in seen:
                continue                 # 같은 판 중복 등장은 1회
            seen.add(key)
            t = tally.setdefault(key, {"cid": p.get("cid"), "name": name,
                                       "games": 0, "wins": 0, "losses": 0, "kda": 0.0})
            t["games"] += 1
            if win:
                t["wins"] += 1
            else:
                t["losses"] += 1
            try:
                t["kda"] += float(p.get("kda") or 0)
            except (TypeError, ValueError):
                pass
    rows = [t for t in tally.values() if t["games"] >= min_games]
    if len(rows) < 3:
        rows = [t for t in tally.values() if t["games"] >= fallback]
    rows.sort(key=lambda t: (100.0 * t["wins"] / t["games"], -t["losses"], -t["games"],
                             -(t["kda"] / t["games"]), t["name"]))
    return [{"cid": t["cid"], "name": t["name"], "games": t["games"],
             "wins": t["wins"], "losses": t["losses"],
             "kda": round(t["kda"] / t["games"], 2),
             "winrate": round(100.0 * t["wins"] / t["games"], 1)} for t in rows]


def _squad(members, details, session, day=None, detail_deadline=None):
    # 한 요청에서 상세를 받는 데 쓸 수 있는 시간 — api/load 처럼 다른 일까지 하는 요청은 '남은 시간'을 넘긴다.
    detail_deadline = DETAIL_DEADLINE if detail_deadline is None else max(0.5, detail_deadline)
    day = day or today_kst()
    by_game = {}
    for key, md in members.items():
        for g in md.get("games", []):
            entry = by_game.setdefault(g["id"], {"id": g["id"], "win": g["win"],
                                                 "queue": g.get("queue"), "ago": g.get("ago"),
                                                 "ts": g.get("ts"), "when": g.get("when"),
                                                 "mins": g.get("mins")})
            entry.setdefault("members", []).append(key)
    # 우리 방 2명 이상이 같은 판에 잡힌 경기 (같은 팀인지는 상세로 확인한다)
    # 한 사람의 두 계정이 같은 판에 잡히는 일은 없지만, 판정은 '사람 수'로 해 둔다
    shared_all = [g for g in by_game.values()
                  if len({PERSON_OF.get(k, k) for k in g["members"]}) >= 2]
    shared_all.sort(key=lambda g: (g.get("ts") or ""), reverse=True)
    todays = [g for g in shared_all if _day_of(g.get("ts")) == day]

    history, tries = _read_history()
    tries_changed = False

    if session is not None:
        # 1) 오늘 판은 반드시 상세를 받는다 — 오늘 베스트/워스트의 근거
        _fill_details(session, members, details,
                      [g for g in todays if _detail_missing(details, g["id"])][:DETAIL_GAMES],
                      retries=2, deadline=detail_deadline * 0.6)
        # 2) 지난 날짜 판의 상세는 조금씩 채워 영구 누적에 남긴다 (최근 것부터)
        older = [g for g in shared_all
                 if _day_of(g.get("ts")) and _day_of(g.get("ts")) != day]
        need_old = [g for g in older
                    if (history.get(g["id"]) or {}).get("v") != DETAIL_VERSION
                    and tries.get(g["id"], 0) < BACKFILL_TRIES][:BACKFILL_GAMES]
        filled, failed = _fill_details(session, members, details, need_old, retries=2,
                                       deadline=detail_deadline * 0.4)
        for gid in failed:
            tries[gid] = tries.get(gid, 0) + 1
            tries_changed = True

    # 3) 새로 확보한 2인+ 함께한 경기를 누적 저장소에 병합 (append/upsert by gid)
    #    저장된 판의 한줄평도 여기서 현재 문구 버전으로 다시 쓴다 — 문구 버전이 오르면 지난 판도 함께 바뀐다.
    merged = bool(_refresh_comments(history))
    for g in shared_all:
        players = (details.get(g["id"]) or {}).get("players") or []
        if not players:
            continue
        cur = history.get(g["id"]) or {}
        if cur.get("v") == DETAIL_VERSION and cur.get("allies"):
            continue
        entry = _game_from_detail(g, players, (details.get(g["id"]) or {}).get("v") or 0)
        if not entry:
            continue            # 같은 팀 2명 조건을 못 채운 판은 기록하지 않는다
        history[g["id"]] = entry
        merged = True
    # 예전에 적 팀 pos 없이 쌓인 기록·라인 빠진 누적 기록을 상세로 보정한다
    if _repair_lanes(history, details):
        merged = True
    if merged or tries_changed:
        _write_history(history, tries)

    # 오늘 함께 뛴(같은 팀 2명 이상) 경기 — 오늘 베스트/워스트의 근거
    today_games, player_agg, detail_gap = [], {}, False
    for g in todays[:DETAIL_GAMES]:
        players = (details.get(g["id"]) or {}).get("players") or []
        if not players:
            detail_gap = True
            continue
        ally_team = next((p["team"] for p in players if p.get("me")), players[0]["team"])
        rows = _rows_for(players, ally_team, g["win"])
        if len({PERSON_OF.get(r["who"], r["who"]) for r in rows if r.get("who")}) < 2:
            continue
        today_games.append(g)
        for p in rows:
            who = p.get("who")
            if not who:
                continue
            a = player_agg.setdefault(who, {"games": 0, "rate": 0.0, "k": 0, "d": 0, "a": 0,
                                            "dshare": 0, "vision": 0})
            a["games"] += 1
            a["rate"] += p["rate"]
            a["k"] += p.get("k") or 0
            a["d"] += p.get("d") or 0
            a["a"] += p.get("a") or 0
            a["dshare"] += p.get("dshare") or 0
            a["vision"] += p.get("vision") or 0
    if not todays and not today_games:
        detail_gap = False

    ranked = []
    for who, a in player_agg.items():
        md = members.get(who) or {}
        n = a["games"]
        prior = 4.0  # 소표본 보정: 1~2판만 뛰고 높은 점수가 나온 것처럼 보이는 걸 걸러낸다
        ranked.append({"who": who, "name": md.get("name"), "tag": md.get("tag"),
                       "games": n, "rating": round((a["rate"] + 55.0 * prior) / (n + prior), 1),
                       "raw": round(a["rate"] / n, 1),
                       "kda": round((a["k"] + a["a"]) / max(1, a["d"]), 2),
                       "k": a["k"], "d": a["d"], "a": a["a"],
                       "dshare": round(a["dshare"] / n), "vision": round(a["vision"] / n)})
    ranked.sort(key=lambda r: -r["rating"])
    # 베스트/워스트는 오늘 2판 이상 뛴 사람부터 뽑고, 없으면 1판부터 반영한다.
    eligible = [r for r in ranked if r["games"] >= 2] or ranked
    mvp_rank = eligible[0] if eligible else None
    worst_rank = eligible[-1] if len(eligible) > 1 else None

    # 누적 경기 보드 — 지난 날짜 판까지 최신순 (payload 한도 안에서)
    hist = sorted(history.values(), key=lambda x: (x.get("ts") or ""), reverse=True)
    board = hist[:BOARD_GAMES]
    nemesis = _nemesis(hist)          # 상대로 자주·아프게 진 챔피언 순위 (맞춤 밴픽)

    if len(details) > KEEP_DETAILS:
        keep = {g["id"] for g in hist[:KEEP_DETAILS]} | {g["id"] for g in todays}
        for gid in list(details):
            if gid not in keep:
                details.pop(gid, None)

    wins = sum(1 for g in today_games if g["win"])
    label = "%d.%d.%d(%s)" % (int(day[0:4]), int(day[5:7]), int(day[8:10]),
                               WEEKDAY_KO[datetime.strptime(day, "%Y-%m-%d").weekday()])
    squad = {"window": len(today_games), "day": day, "day_label": label,
             "detail_gap": detail_gap,
             "games": board, "total_games": len(hist), "shown_games": len(board),
             "history_days": len({g.get("day") for g in hist if g.get("day")}),
             "date_range": {"start": hist[-1].get("day") if hist else day,
                            "end": hist[0].get("day") if hist else day, "day": day},
             "summary": {"games": len(today_games), "wins": wins,
                         "losses": len(today_games) - wins,
                         "winrate": round(100 * wins / len(today_games), 1) if today_games else 0,
                         "streak": _streak(hist, day)},
             "recent": [{"win": g["win"], "when": g.get("when")} for g in today_games[:10]],
             "ranking": ranked[:12],
             "nemesis": nemesis[:3],
             "nemesis_all": nemesis,
             "nemesis_basis": len(hist),
             "awards": _daily_awards(hist),
             "mvp": mvp_rank,
             "worst": worst_rank,
             "member_mvp": ranked[0] if ranked else None,
             "member_worst": ranked[-1] if ranked else None}
    return squad


# ---------------------------------------------------------------- cache & votes
def _read_cache():
    try:
        with open(CACHE_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:  # noqa: BLE001
        return {}


def _write_cache(data, details):
    tmp = CACHE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump({"members": data["members"], "details": details, "version": data["version"],
                   "fetched_at": data["fetched_at"], "_ts": time.time()}, f, ensure_ascii=False)
    os.replace(tmp, CACHE_PATH)


def load_cache_data():
    cache = _read_cache()
    if not cache.get("members"):
        return None
    members = cache["members"]
    squad = _squad(members, cache.get("details") or {}, None)
    data = {"fetched_at": cache.get("fetched_at"), "members": members,
            "order": [m["key"] for m in MEMBERS], "squad": squad, "errors": []}
    data["version"] = _version(members, squad)
    return data


# ---------------------------------------------------------------- 자동 갱신 시각
# 요청마다 프로세스가 새로 뜨므로 '마지막 갱신 시각'은 파일에 남긴다.
def _last_refresh_at():
    """마지막으로 fow.lol 갱신 + 전적 재수집이 끝난 시각(epoch). 파일이 없으면 캐시를 쓴 시각."""
    try:
        with open(REFRESH_PATH, encoding="utf-8") as f:
            at = float(json.load(f).get("at") or 0)
        if at > 0:
            return at
    except Exception:  # noqa: BLE001
        pass
    return float(_read_cache().get("_ts") or 0)


def _mark_refresh():
    """갱신·재수집이 끝난 시각을 남긴다 — 다음 /api/load 가 LOAD_REFRESH_GAP 초 안이면 건너뛴다."""
    try:
        tmp = REFRESH_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"at": time.time()}, f)
        os.replace(tmp, REFRESH_PATH)
    except Exception:  # noqa: BLE001
        pass


def _claim_refresh(now):
    """지금 갱신을 돌려도 되는지 — 간격이 지났고 다른 요청이 갱신 중이 아닐 때만 참.

    30초 안(페이지가 initialData 직후 api/load 를 한 번 더 부르는 경우 등)에는 겹쳐 돌리지 않고,
    앱을 두 사람이 동시에 열어도 9계정을 두 번 긁어 429를 맞지 않게 파일 하나로 잠근다.
    """
    if now - _last_refresh_at() < LOAD_REFRESH_GAP:
        return False
    try:
        os.close(os.open(REFRESH_INFLIGHT, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
        return True
    except FileExistsError:
        try:
            if now - os.path.getmtime(REFRESH_INFLIGHT) > REFRESH_LEASE:   # 죽은 요청이 남긴 잠금
                os.remove(REFRESH_INFLIGHT)
                os.close(os.open(REFRESH_INFLIGHT, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
                return True
        except Exception:  # noqa: BLE001
            pass
        return False
    except Exception:  # noqa: BLE001
        return False


def _release_refresh():
    try:
        os.remove(REFRESH_INFLIGHT)
    except Exception:  # noqa: BLE001
        pass


def _renew_and_build(deadline, session=None, budget=LOAD_RENEW_BUDGET):
    """fow.lol 갱신(renew) → 최신 전적 재수집. 렌더링 없이 data·details 만 돌려준다.
    deadline(epoch)을 넘기면 그 안에서만 갱신·상세 수집을 한다 (요청 예산 7.2초에 걸리지 않게)."""
    import requests
    session = session or requests.Session()
    renew = _renew_members(session, budget=max(0.5, min(budget, deadline - time.time() - 1.4)),
                           deadline=deadline - 0.6)
    data, details = build_data(session, detail_deadline=deadline - time.time() - 0.4, deadline=deadline)
    return data, details, renew


def _votes():
    try:
        with open(VOTE_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:  # noqa: BLE001
        return {}


def _tally():
    votes = _votes()
    counts = {m["key"]: 0 for m in MEMBERS}
    for target in votes.values():
        if target in counts:
            counts[target] += 1
    return {"counts": counts, "total": sum(counts.values())}


# 화면은 멤버별 최근 판에서 승패·챔피언만 쓴다 (초기 데이터 64KB 한도 안에 들도록)
GAME_FIELDS = ("win", "draw", "champ", "champ_id")
ROW_FIELDS = ("name", "tag", "who", "cid", "champ", "k", "d", "a", "kda", "kp", "dshare", "csmin",
              "rate", "dmg", "gold", "cs", "vision", "cw", "spells", "items", "wp", "wk", "person", "pos", "tier")


def _compact_member(m):
    out = {k: m.get(k) for k in ("key", "real", "name", "tag", "ranks")}
    out["champs"] = [{k: c.get(k) for k in ("champ", "cid", "games", "wins", "losses", "winrate", "kda")
                      if c.get(k) is not None}
                     for c in (m.get("champs") or [])]
    # 최근 판 목록은 승/패·챔피언만 있으면 화면(개인 승률·대표 챔피언)이 그려진다.
    # 60KB 한도 안에 롤체 4탭까지 실어야 해서 14판까지만, false 인 플래그는 빼고 싣는다(없으면 false).
    gs = []
    for g in (m.get("games") or [])[:MEMBER_GAMES_EMBED]:
        it = {}
        if g.get("win"):
            it["win"] = True
        if g.get("draw"):
            it["draw"] = True
        if g.get("champ"):
            it["champ"] = g["champ"]
        if g.get("champ_id") is not None:
            it["champ_id"] = g["champ_id"]
        gs.append(it)
    out["games"] = gs
    return out


def _compact_nemesis(rows):
    """천적 순위는 [cid, 이름, 만남, 승, 패, 승률, 상대 평균 KDA] 배열로 —
    30여 종을 객체로 보내면 64KB를 넘긴다."""
    return [[c.get("cid"), c.get("name"), c.get("games"), c.get("wins"),
             c.get("losses"), c.get("winrate"), c.get("kda")] for c in (rows or [])]


def _compact_rows(rows):
    """참가자 행은 ROW_FIELDS 순서의 배열로 내려보낸다 (객체 키만큼 64KB를 잡아먹지 않게).
    라인 정보가 있으면 탑→정글→미드→원딜→서폿 순으로 정렬해 내보낸다 — 화면이 같은 라인끼리 나란히 비교할 수 있게."""
    return [[p.get(f) for f in ROW_FIELDS] for p in _lane_sorted_rows(rows)]


def _compact(data):
    """페이지가 실제로 쓰는 필드만 남긴다 (앱이 미리 받아 두는 초기 데이터는 64KB까지)."""
    sq = data.get("squad") or {}
    games = []
    for g in sq.get("games") or []:
        item = {k: g.get(k) for k in ("id", "day", "win", "queue", "ago", "when", "mins",
                                      "comment", "ckind")}
        item["allies"] = _compact_rows(g.get("allies"))
        item["enemies"] = _compact_rows(g.get("enemies"))
        games.append(item)
    return {"fetched_at": data.get("fetched_at"),
            "errors": data.get("errors") or [],
            "order": data.get("order") or [],
            "members": {k: _compact_member(m) for k, m in (data.get("members") or {}).items()},
            "squad": {"window": sq.get("window"), "summary": sq.get("summary"),
                      "day": sq.get("day"), "day_label": sq.get("day_label"),
                      "detail_gap": sq.get("detail_gap"),
                      "total_games": sq.get("total_games"),
                      "shown_games": sq.get("shown_games"),
                      "history_days": sq.get("history_days"),
                      "date_range": sq.get("date_range"),
                      "recent": sq.get("recent"), "mvp": sq.get("mvp"), "worst": sq.get("worst"),
                      "ranking": sq.get("ranking"), "awards": sq.get("awards"),
                      "nemesis": sq.get("nemesis") or [],
                      "nemesis_all": _compact_nemesis(sq.get("nemesis_all")),
                      "nemesis_basis": sq.get("nemesis_basis"),
                      "games": games}}


def _payload(data, uid=None):
    """전적 본문 + 투표 — CPU·파일 작업만 한다(네트워크 없음).
    uid 는 요청 스레드 밖(워치독 스레드)에서도 만들 수 있게 미리 받아 둔다."""
    out = _compact(data)
    out["votes"] = _tally()
    out["my_vote"] = _user_vote(uid)
    return out


def _user_vote(uid=None):
    if uid is None:
        uid = request.headers.get("X-User") or ""
    return _votes().get(uid) if uid else None


# api/load 한 통에 카드·뉴스·패치까지 실어 보낸다 — 보기 전용(공유) 링크에서는 fetch("api/...")가
# 백엔드에 닿지 못하고 window.initialData 만 들어오므로, 탭 세 개도 여기 실려 있어야 바로 뜬다.
LOAD_EMBED_DROP = ("generated_at", "cached", "stale", "message", "error")
LOAD_SOFT_LIMIT = 60000   # api/load 응답 목표 크기(바이트) — 앱 초기 데이터 64KB 한도 안
MEMBER_GAMES_EMBED = 14   # 멤버별로 api/load 에 싣는 최근 판 수 — 롤체 4탭까지 함께 60KB 안에 넣기 위한 값


def _embed(obj):
    """api/load 에 함께 싣는 카드·뉴스·패치 — 호출마다 달라지는 값은 빼서
    앱이 '새 값이 있다'며 새로고침을 계속 권하지 않게 한다."""
    if not isinstance(obj, dict):
        return None
    return {k: v for k, v in obj.items() if k not in LOAD_EMBED_DROP}


def _embed_live(d):
    """api/load 에 싣는 실시간 레이더·스카우팅 스냅샷 — 조회할 때마다 달라지는 시각
    (checked_at·checked_epoch)은 빼서 앱이 '새 값이 있다'며 새로고침을 계속 권하지 않게 한다.
    보기 전용(공유) 링크는 api/live 에 닿지 못하므로 이 스냅샷만 보고 그린다."""
    if not isinstance(d, dict):
        return None
    return {k: v for k, v in d.items() if k not in ("checked_at", "checked_epoch")}


def _patch_cached_payload():
    """패치 노트는 네트워크를 다시 타지 않고 저장된 캐시만 싣는다 (api/load 10초 한도)."""
    try:
        with open(PATCH_PATH, encoding="utf-8") as f:
            cached = json.load(f)
    except Exception:  # noqa: BLE001
        return None
    data = cached.get("data")
    return _embed(data) if isinstance(data, dict) else None


def _json_bytes(payload):
    return json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


TFT_META_PATH = os.path.join(DATA_DIR, "tft_meta_cache.json")   # 메타덱(롤체지지 추천덱·실전 통계) 1시간 캐시
TFT_MATCH_PATH = os.path.join(DATA_DIR, "tft_matches.json")     # 판별 로비(8명) 상세 — 펼쳤을 때만 쓴다
TFT_PLAYERS_PATH = os.path.join(DATA_DIR, "tft_players.json")   # puuid → 닉네임(한 번 받으면 계속)
TFT_LOBBY_HOLD_PATH = os.path.join(DATA_DIR, "tft_lobby_hold")  # 로비 CDN 429 뒤 쉬는 시각(epoch)
TFT_REF_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tft_ref.json")
TFT_META_URL = "https://lolchess.gg/meta"
TFT_DECKS_URL = "https://lolchess.gg/decks?hl=ko"      # 실전 1티어 상세(레벨·기물·아이템·순방률)
TFT_META_TTL = 3600      # 메타덱 캐시 수명(초) — 1시간
TFT_META_BUDGET = 4.0    # 메타덱 한 번 받는 데 쓰는 최대 시간(초)
TFT_META_INFLIGHT = os.path.join(DATA_DIR, "tft_meta_inflight")
TFT_LOBBY_KEEP = 48      # tft_matches.json 에 남겨 두는 최근 판 수
TFT_SQUAD_PATH = os.path.join(DATA_DIR, "tft_squad_history.json")  # 우리 2명 이상이 함께한 판 누적
TFT_SQUAD_MAX = 240      # tft_squad_history.json 에 남겨 두는 '함께한 판' 수
TFT_LOBBY_EMBED = 3      # api/load 에 실어 보내는 로비 수(보기 전용 링크에서 펼쳐 보기)
TFT_WIN_DECKS = 8        # 1등 덱 박제관에 보여줄 판 수
TFT_PROFILE_N = 10       # 성향 분석에 쓰는 멤버별 최근 판 수


def _tft_refkey(s):
    """DA_Seraphine19_Indie · DA_Arcanist19_Emblem → seraphine / arcanistemblem
    (tft_ref.json 의 키와 같은 규칙 — 페이지 스프라이트 칸 번호를 서버와 맞춘다)"""
    s = re.sub(r"^DA_", "", s or "")
    s = re.sub(r"_UniqueTrait$", "", s)
    s = re.sub(r"19_Emblem$", "Emblem", s)
    s = re.sub(r"_Artifact_", "", s)
    s = re.sub(r"19$", "", s)
    s = re.sub(r"[^0-9A-Za-z]", "", s)
    return s.lower()


# 롤체 시즌19 참조표 — tft_ref.json 과 같은 내용을 소스에 그대로 넣는다.
# (미니앱은 .json 파일을 폴더에 함께 올리지 못해, app.py 하나로 자족해야 한다. 늘 화면 스프라이트
#  칸 번호와 같은 순서다: tft-champ.jpg / tft-trait.png / tft-item.png)
_TFT_KEYS = {
    "ch": (
        "ahri", "akali", "akaliap", "alistar", "alune", "amumu", "annie", "aphelios", "ashe", "aurora", "bard",
        "baronnashor", "braum", "briar", "camille", "draven", "drmundo", "ekko", "elise", "evelynn", "ezreal",
        "galio", "garen", "gnar", "gragas", "graves", "gwen", "illaoi", "infernalidol", "janna", "jax", "jhin",
        "jinx", "kaisa", "karthus", "katarina", "kayle", "kayn", "kennen", "kobuko", "ksante", "leesin", "leona",
        "lillia", "locke", "lucian", "lulu", "lux", "malzahar", "mel", "missfortune", "mordekaiser", "nasus", "neeko",
        "nidalee", "nunuwillump", "oceansong19bongos", "oceansong19maracas", "oceansong19panflute",
        "oceansong19rainstick", "oceansong19steeldrums", "oceansong19ukelele", "olaf", "pyke", "qiyana", "rakan",
        "rakanclone", "rell", "renataglasc", "renekton", "samira", "senna", "seraphine", "seraphinerisingstar",
        "seraphinesuperstar", "sett", "shyvana", "smeech", "sona", "swain", "syndra", "taliyah", "taric", "teemo",
        "thresh", "tibbers", "tristana", "twistedfate", "varus", "vayne", "vi", "viego", "vladimir", "wukong",
        "xayah", "yasuo", "yone", "yorick", "yunara", "yuumi", "zac", "zeri", "ziggs", "zoe"
    ),
    "tr": (
        "8bit", "arcanist", "beachpop", "beatmaster", "bodyguard", "boyband", "choreographer", "classical", "collab",
        "composer", "country", "disco", "edm", "emo", "encore", "freestyle", "frontman", "goth", "gufeng",
        "heartsteel", "hitmaker", "hypeman", "hyperpop", "illbeats", "indie", "ionicspark", "jazz", "juggernaut",
        "kda", "manager", "mariachi", "melodicheart", "mysticalinstrument", "onemonsterband", "pentakill", "prodigy",
        "producer", "recordmogul", "renegade", "risingstar", "rnb", "rock", "slayer", "superstar", "swiftstriker",
        "synthwave", "tango", "trickshot", "truedamage", "windblessed"
    ),
    "it": (
        "adaptivehelm", "aegisofdawn", "aegisofdusk", "arcanegauntlet", "bfsword", "blightingjewel", "bloodthirster",
        "bluesentinel", "bramblevest", "cappajuice", "chainvest", "crownguard", "crownguardradiant", "dawncore",
        "dragonsclaw", "eternalpact", "evenshroud", "evenshroudradiant", "fimbulwinter", "fimbulwinterradiant",
        "fishbones", "flickerblade", "forbiddenidol", "forceofnature", "fryingpan", "gamblersblade", "giantsbelt",
        "giantslayer", "guardbreaker", "guardianangel", "guinsoosrageblade", "handofjustice", "hellfirehatchet",
        "hextechgunblade", "horizonfocus", "hullcrusher", "indomitablegauntlet", "infinityedge", "ionicspark",
        "ironwill", "jakshotheprotean", "lastwhisper", "lichbane", "lightshieldcrest", "lordsedge", "ludensecho",
        "ludenstempest", "mittens", "mogulsmail", "morellonomicon", "nashorstooth", "nashorstoothradiant",
        "needlesslylargerod", "negatroncloak", "ornnitemdeathsdance", "ornnitemmuramana", "ornnitemthecollector",
        "ornnitemtrinityforce", "ornnitemzhonyashourglass", "quicksilver", "rabadonsdeathcap",
        "radientarchangelsstaff", "radientbloodthirster", "radientbluebuff", "radientbramblevest",
        "radientdeathblade", "radientdragonsclaw", "radientedgeofnight", "radientgargoylestoneplate",
        "radientgiantslayer", "radientguinsoosrageblade", "radienthandofjustice", "radienthextechgunblade",
        "radientinfinityedge", "radientionicspark", "radientjeweledgauntlet", "radientlastwhisper",
        "radientmorellonomicon", "radientquicksilver", "radientrabadonsdeathcap", "radientredbuff",
        "radientredemption", "radientrunaanshurricane", "radientspearofshojin", "radientstatikkshiv",
        "radientsteadfastheart", "radientstridebreaker", "radientsunfirecape", "radientthiefsgloves",
        "radienttitansresolve", "radientwarmogsarmor", "rapidfirecannon", "recurvebow", "redbuffitem", "redemption",
        "runaanshurricane", "seekersarmguard", "silvermeredawn", "sparringgloves", "spatula", "spearofshojin",
        "statikkshiv", "steadfastheart", "steraksgage", "steraksmegashield", "sunfirecape", "tacticianscape",
        "tacticiansshield", "talismanofascension", "tearofthegoddess", "thiefsgloves", "titanichydra",
        "titansresolve", "voidgauntlet", "voidstaff", "warmogsarmor", "witsend", "arcanistemblem", "beachpopemblem",
        "bodyguardemblem", "classicalemblem", "frontmanemblem", "heartsteelemblem", "hitmakeremblem",
        "illbeatsemblem", "ionicsparkemblem", "kdaemblem", "pentakillemblem", "prodigyemblem", "renegadeemblem",
        "rockemblem", "slayeremblem", "swiftstrikeremblem", "choreographeremblem", "hyperpopemblem", "jazzemblem",
        "juggernautemblem", "manageremblem", "truedamageemblem", "chalice", "ornnitemranduinsomen", "zekesherald",
        "zzrotportal", "bard19uniqueitem", "championduplicator", "goldenitemremover", "itemremover",
        "lesserchampionduplicator", "heartsteel19prismaticquestitem", "heavenscale19dangerousitem",
        "heavenscale19heavenlyprayer", "ionicspark19greaterencore", "ionicspark19largeapconsumable",
        "ionicspark19largeasconsumable", "ionicspark19largecritconsumable", "ionicspark19largehpconsumable",
        "ionicspark19lesserencore", "ionicspark19prismaticquestitem", "ionicspark19smalladconsumable",
        "ionicspark19smallapconsumable", "ionicspark19smallasconsumable", "ionicspark19smallcritconsumable",
        "ionicspark19smallhpconsumable", "kda19prismaticquestitem", "luckyitemchest", "masterworkupgrade",
        "pentakill19prismaticquestitem", "radiantluckyitemchest", "reforger", "scissorsalvager",
        "truedamage19prismaticquestitem", "championduplicator1", "heartsteel19selector1", "heartsteel19selector2"
    ),
}

_TFT_REF = {"n": 0, "ch": {}, "tr": {}, "it": {}}
_TFT_ALIAS = {"ch": {}, "tr": {}, "it": {}}      # ingameKey → 정식 key 별칭(메타 페이지 참조표에서 익힌다)
_TFT_REF_LOCK = threading.Lock()


def _tft_ref():
    """챔피언·시너지·아이템의 정규화 키 → 스프라이트 칸 번호.
    수집이 스레드 4개로 동시에 시작하므로, 다 만든 뒤에야 '준비됐다' 표시를 세운다
    (먼저 표시하면 다른 스레드가 빈 표를 받아 그 계정의 기물·시너지가 통째로 비어 버린다)."""
    if _TFT_REF["n"]:
        return _TFT_REF
    with _TFT_REF_LOCK:
        if _TFT_REF["n"]:
            return _TFT_REF
        raw = dict(_TFT_KEYS)
        try:                              # 폴더에 tft_ref.json 이 함께 있으면 그쪽(최신)을 쓴다
            with open(TFT_REF_PATH, encoding="utf-8") as f:
                disk = json.load(f)
            for kind in ("ch", "tr", "it"):
                if disk.get(kind):
                    raw[kind] = disk[kind]
        except Exception:  # noqa: BLE001
            pass
        for kind in ("ch", "tr", "it"):
            _TFT_REF[kind] = {_tft_refkey(k): i for i, k in enumerate(raw.get(kind) or [])}
        _TFT_REF["n"] = 1
    return _TFT_REF


def _tft_id(kind, s):
    """API 의 문자열 id → 스프라이트 칸 번호 (모르는 값이면 None)."""
    ref = _tft_ref()[kind]
    if not ref:
        return None
    k = _tft_refkey(s)
    if k in ref:
        return ref[k]
    a = _TFT_ALIAS.get(kind, {}).get(k)
    if a and a in ref:
        return ref[a]
    for tok in re.split(r"[^A-Za-z]+", re.sub(r"^DA_", "", s or "")):
        t = tok.lower()
        if t and t in ref:
            return ref[t]
    return None


def _tft_units(part, limit=9):
    """기물: '칸:성급:아이템.아이템' 을 ';' 로 — 화면이 초상화·별·아이템을 그린다."""
    units = list(part.get("units") or [])
    units.sort(key=lambda u: (-(u.get("tier") or 1), -len(u.get("items") or [])))
    out = []
    for u in units[:limit]:
        cid = _tft_id("ch", u.get("character_id"))
        if cid is None:
            continue
        items = [x for x in (_tft_id("it", i) for i in (u.get("items") or [])) if x is not None][:3]
        star = u.get("tier") or 1
        try:
            star = max(1, min(3, int(star)))
        except Exception:  # noqa: BLE001
            star = 1
        out.append("%d:%d:%s" % (cid, star, ".".join(str(x) for x in items)))
    return ";".join(out)


def _tft_traits(part, limit=4):
    """핵심 시너지: '칸:기물수:등급' (등급 1동 2은 3금 4프리즘)."""
    ts = [t for t in (part.get("traits") or []) if (t.get("style") or 0) > 0]
    ts.sort(key=lambda t: (-(t.get("style") or 0), -(t.get("num_units") or 0)))
    out = []
    for t in ts:                      # 참조표에 없는 고유 시너지(챔피언 전용)는 건너뛰고 다음 것을 채운다
        tid = _tft_id("tr", t.get("name"))
        if tid is None:
            continue
        out.append("%d:%d:%d" % (tid, t.get("num_units") or 0, t.get("style") or 1))
        if len(out) >= limit:
            break
    return ",".join(out)


def _tft_slug(m):
    """도마악 + KR1 → URL 에 넣을 '도마악-KR1'"""
    return urllib.parse.quote((m.get("name") or "") + "-" + (m.get("tag") or ""), safe="")


def _tft_get(session, url, deadline=None):
    """롤체 API GET — 404 는 None('이 계정은 롤체 기록이 없다'), 나머지 오류는 예외로 넘긴다."""
    timeout = TFT_REQ_TIMEOUT
    if deadline:
        timeout = max(0.6, min(TFT_REQ_TIMEOUT, deadline - time.time()))
    r = session.get(url, timeout=timeout, headers={
        "User-Agent": HEADERS["User-Agent"],
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "ko-KR,ko;q=0.9",
    })
    if r.status_code == 404:
        return None
    r.raise_for_status()
    return r.json()


def _tft_namekey(s):
    """DA_GlitterBomb19 · DA_19_Ahri · DA_Amumu19_UniqueTrait → glitterbomb / ahri / amumu"""
    s = re.sub(r"_UniqueTrait$", "", s or "")
    s = re.sub(r"^DA_", "", s)
    s = re.sub(r"\d+$", "", s)
    s = re.sub(r"[^0-9A-Za-z]", "", s).lower()
    return re.sub(r"^\d+", "", s)


def _tft_names(session, season, deadline):
    """시너지·유닛 id → 한국어 이름 표. 일주일에 한 번만 받아 파일로 둔다.
    이름표를 못 받으면 빈 표를 돌려주고, 화면은 이름을 tft_ref.json 의 한국어 표로 그린다."""
    try:
        with open(TFT_NAMES_PATH, encoding="utf-8") as f:
            cached = json.load(f)
        if cached.get("season") == season and time.time() - (cached.get("_ts") or 0) < 7 * 86400:
            return {"t": cached.get("t") or {}, "c": cached.get("c") or {}}
    except Exception:  # noqa: BLE001
        pass
    try:
        traits = _tft_get(session, TFT_API + "/data/traits?hl=ko&season=" + season, deadline) or {}
        champs = _tft_get(session, TFT_API + "/data/champions?hl=ko&season=" + season, deadline) or {}
        tm, cm = {}, {}
        for t in traits.get("traits") or []:
            for k in (t.get("key"), t.get("ingameKey")):
                n = _tft_namekey(k)
                if n and t.get("name"):
                    tm.setdefault(n, t["name"])
        for c in champs.get("champions") or []:
            for k in (c.get("key"), c.get("ingameKey")):
                n = _tft_namekey(k)
                if n and c.get("name"):
                    cm.setdefault(n, c["name"])
        if tm:
            tmp = TFT_NAMES_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"_ts": time.time(), "season": season, "t": tm, "c": cm}, f, ensure_ascii=False)
            os.replace(tmp, TFT_NAMES_PATH)
        return {"t": tm, "c": cm}
    except Exception:  # noqa: BLE001
        return {"t": {}, "c": {}}


# ---------------------------------------------------------------- MetaTFT (주 수집 경로)
#  프로필 하나에 티어·시즌 판수·최근 판(24판) 요약이 다 오고, summary.units 는 itemNames 로 아이템을 준다.
#  기존 _tft_units/_tft_traits 가 읽는 모양(items 키)으로 맞춰 주면 스프라이트 칸 번호 매핑
#  (_tft_id · _TFT_KEYS · tft-champ.jpg / tft-trait.png / tft-item.png)이 그대로 동작한다.
_MT_RATING_RE = re.compile(r"^([A-Z]+)(?:\s+([IVX]+))?\s+(\d+)\s*LP$")


def _mt_rating(txt):
    """'SILVER II 75 LP' → ('SILVER', 'II', 75). 마스터 이상은 로마 숫자가 없다('MASTER 350 LP')."""
    m = _MT_RATING_RE.match((txt or "").strip().upper())
    if not m:
        return "", "", 0
    return m.group(1), (m.group(2) or ""), int(m.group(3))


def _mt_url(m):
    return "%s/%s/%s" % (TFT_MT_API, urllib.parse.quote(m.get("name") or "", safe=""),
                          urllib.parse.quote(m.get("tag") or "", safe=""))


def _mt_get(session, url, deadline=None):
    """MetaTFT GET — 404 는 None(아직 모르는 계정: MetaTFT 가 갱신을 걸어 둔다), 그 밖의 오류는 예외."""
    timeout = TFT_REQ_TIMEOUT
    if deadline:
        timeout = max(0.6, min(TFT_REQ_TIMEOUT, deadline - time.time()))
    r = session.get(url, timeout=timeout, headers={
        "User-Agent": HEADERS["User-Agent"],
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "ko-KR,ko;q=0.9",
    })
    if r.status_code == 404:
        return None
    r.raise_for_status()
    return r.json()


def _mt_refresh_all(pool, deadline=None, cap=TFT_REFRESH_CAP, reserve=TFT_LOOKUP_RESERVE):
    """MetaTFT 에 '이 계정들의 최신 판을 라이엇에서 다시 긁어라'를 계정별로 병렬로 걸어 둔다(POST refresh_by_riotid).

    공개 프로필(lookup_by_riotid)만 부르면 MetaTFT 쪽 캐시(summoner.last_refreshed)가 멈춘 채로 와서
    몇 시간 전 판까지만 보일 때가 있다. refresh 를 먼저 걸면 MetaTFT 가 새 판을 받아 두고,
    곧바로 부르는 lookup 이 그 판을 들고 온다(실측: 9계정 0.5초, last_refreshed 즉시 갱신).
    · cap 초까지만 기다린다 — 늦은 계정은 버리고 lookup 을 그대로 진행한다(그 판은 다음 수집에 온다).
    · POST 가 status "queued" 로 끝나면(새로 긁기 시작) MetaTFT 가 새 판을 받아 둘 시간을 최대 0.85초 쉰다.
      이미 completed 만 왔으면 0초 — 그러지 않으면 곧바로 부른 lookup 이 직전 캐시만 돌려줘 방금 끝난 판이 빠진다.
    · GET 은 지난 작업 상태(queued/completed/not_queued)만 돌려주고 갱신을 걸지 않는다 — POST 로 부른다.
    · 계정마다 짧은 쿨다운이 있어 그 안에서는 'completed' 만 오고 다시 걸지 않는다(응답 ~100B).
      그래서 30초 TTL 마다 불러도 MetaTFT 쪽 부담이 늘지 않는다.
    반환: 200 을 받은 계정 수(검증·로그용 — 결과는 lookup 이 들고 오므로 쓰지 않는다).
    """
    import requests
    now = time.time()
    until = now + max(0.0, cap)
    if deadline:
        until = min(until, deadline - reserve)
    if not pool or until - now < 0.2:
        return 0
    ok = [0]
    queued = [False]     # POST 응답에 status == "queued" 가 하나라도 있었는가
    lock = threading.Lock()

    def one(m):
        s = requests.Session()
        try:
            url = "%s/%s/%s" % (TFT_MT_REFRESH_API,
                                urllib.parse.quote(m.get("name") or "", safe=""),
                                urllib.parse.quote(m.get("tag") or "", safe=""))
            timeout = max(0.4, min(TFT_REQ_TIMEOUT, until - time.time()))
            r = s.post(url, timeout=timeout, headers={
                "User-Agent": HEADERS["User-Agent"],
                "Accept": "application/json, text/plain, */*",
                "Accept-Language": "ko-KR,ko;q=0.9",
            })
            if r.status_code == 200:
                with lock:
                    ok[0] += 1
                # 'queued' = MetaTFT 가 이제 막 라이엇에서 새 판을 긁기 시작했다 — 곧바로 lookup 하면
                # 아직 직전 캐시만 와서 방금 끝난 판이 빠진다. 그래서 하나라도 queued 면 아래에서 잠깐 쉰다.
                try:
                    if (r.json() or {}).get("status") == "queued":
                        with lock:
                            queued[0] = True
                except Exception:  # noqa: BLE001 — 본문이 JSON 이 아니어도 갱신 자체는 걸린 것으로 본다
                    pass
        except Exception:  # noqa: BLE001 — 갱신은 덤이다. 늦거나 막혀도 lookup 이 지난 값을 지킨다
            pass
        finally:
            s.close()

    ex = ThreadPoolExecutor(max_workers=max(1, min(TFT_MT_WORKERS, len(pool))))
    try:
        futs = [ex.submit(one, m) for m in pool]
        try:
            for _ in as_completed(futs, timeout=max(0.2, until - time.time())):
                pass
        except FuturesTimeoutError:
            pass          # 늦은 계정은 버린다 — 스레드는 곧 스스로 끝난다
    finally:
        ex.shutdown(wait=False)
    # 갱신이 실제로 걸렸으면(queued) MetaTFT 가 라이엇에서 새 판을 긁어 둘 시간을 조금 준다 — 실측 0.7~1.0초.
    # 이미 completed 만 왔으면(쿨다운 안) 0초 — 쓸데없는 지연을 만들지 않는다. 최대 0.85초,
    # 그리고 lookup 몫(reserve)을 깎지 않는 선까지만.
    if queued[0]:
        if deadline:
            wait = min(0.85, max(0.0, deadline - time.time() - reserve))
        else:
            wait = 0.85
        if wait > 0:
            time.sleep(wait)
    return ok[0]


def _mt_part_units(units):
    """MetaTFT 기물(itemNames) → _tft_units 가 읽는 모양(items 키)."""
    return [{"character_id": u.get("character_id"), "tier": u.get("tier"),
             "items": u.get("itemNames") if u.get("itemNames") is not None else (u.get("items") or [])}
            for u in (units or [])]


def _mt_traits_sum(strs, limit=4):
    """요약의 시너지 문자열('DA_Renegade19_4') → '칸:기물수:등급'.
    뒤 숫자는 등급/단계 값이라 기물 수가 아니다 — 그래서 기물 수는 0(화면은 숫자를 숨긴다)으로 두고,
    등급도 1로 둔다. 로비(CDN JSON)를 받으면 그 판은 실제 기물 수·등급으로 덮어 그린다."""
    out = []
    for s in strs or []:
        name = str(s).rpartition("_")[0] or str(s)
        tid = _tft_id("tr", name)
        if tid is None:
            continue                     # 참조표에 없는 고유 시너지는 건너뛴다
        out.append(tid)
        if len(out) >= limit:
            break
    return ",".join("%d:0:1" % tid for tid in out)


def _mt_one(session, m, deadline, prev):
    """MetaTFT 한 계정 — 프로필 하나로 티어·랭크·시즌 판수·TOP4·최근 판(요약)을 다 받는다.
    반환: (계정 레코드, {matchId: 로비 JSON 주소}). 못 받으면 (None, {}) 로 지난 캐시를 지킨다."""
    d = None
    for attempt in (0, 1):
        d = _mt_get(session, _mt_url(m), deadline)
        if d is not None:
            break
        # MetaTFT 가 모르는 계정은 첫 조회에 갱신을 걸어 두고 몇 초 뒤 답한다 — 한 번만 더 물어본다
        if attempt == 0:
            left = (deadline - time.time()) if deadline else 1.4
            if left < 1.4:
                break
            time.sleep(0.9)
    if d is None:
        if prev.get("matches") or prev.get("leagues"):
            return None, {}
        return {"state": 0, "at": time.time(), "leagues": [], "matches": [],
                "puuid": prev.get("puuid")}, {}
    su = d.get("summoner") or {}
    rk = d.get("ranked") or {}
    stats = (d.get("ranked_season_stats") or {}).get("1100") or {}     # 1100 = 랭크
    tier, rank, lp = _mt_rating(rk.get("rating_text"))
    try:
        plays = int(stats.get("total") or rk.get("num_games") or 0)
    except Exception:  # noqa: BLE001
        plays = 0
    tops = 0
    for x in (stats.get("placements") or [])[:4]:
        try:
            tops += int(x or 0)
        except Exception:  # noqa: BLE001
            continue
    out = {"state": 1, "at": time.time(), "leagues": [], "puuid": su.get("puuid") or prev.get("puuid")}
    if tier:
        out["leagues"].append({"q": "RANKED_TFT", "tier": tier, "rank": rank, "lp": lp,
                               "plays": plays, "tops": tops})
    rows, urls = [], {}
    for mt in d.get("matches") or []:
        mid = int(re.sub(r"\D", "", str(mt.get("riot_match_id") or "")) or 0)
        if not mid:
            continue
        sm = mt.get("summary") or {}
        try:
            rows.append({"id": mid, "at": int(mt.get("match_timestamp") or 0),
                         "q": int(mt.get("queue_id") or 0), "p": int(mt.get("placement") or 0),
                         "lv": int(sm.get("level") or 0), "lr": int(sm.get("last_round") or 0),
                         "g": int(mt.get("game_duration") or 0),
                         "t": _mt_traits_sum(sm.get("traits")),
                         "u": _tft_units({"units": _mt_part_units(sm.get("units"))})})
        except Exception:  # noqa: BLE001
            continue
        u = mt.get("match_data_url")
        if u:
            urls[mid] = u
    rows.sort(key=lambda x: -(x.get("at") or 0))
    out["matches"] = rows
    out["state"] = 1 if (rows or out["leagues"]) else 0
    return out, urls


def _mt_lobby(session, mid, url, deadline):
    """한 판의 로비 8명(CDN JSON) → 기존 로비 레코드 + puuid→닉네임 표.
    이 CDN(matches3.metatft.com)은 Cloudflare 가 시간당 한도를 건다 — 429 면 한동안 로비 수집을 쉰다."""
    try:
        d = _mt_get(session, url, deadline)
    except Exception as err:  # noqa: BLE001
        resp = getattr(err, "response", None)
        if resp is not None and getattr(resp, "status_code", 0) == 429:
            try:
                wait = int(resp.headers.get("Retry-After") or 0)
            except Exception:  # noqa: BLE001
                wait = 0
            _tft_lobby_hold(wait or 900)
        return None, {}
    if not d:
        return None, {}
    info = d.get("info") or {}
    parts, names = [], {}
    for p in info.get("participants") or []:
        parts.append({"placement": p.get("placement"), "puuid": p.get("puuid"),
                      "level": p.get("level"), "lastRound": p.get("last_round"),
                      "goldLeft": p.get("gold_left"), "traits": p.get("traits") or [],
                      "units": _mt_part_units(p.get("units"))})
        if p.get("puuid") and p.get("riotIdGameName"):
            names[p["puuid"]] = [p.get("riotIdGameName") or "", p.get("riotIdTagline") or ""]
    try:
        rec = _tft_lobby_rec({"participants": parts,
                              "gameCreatedAt": info.get("game_datetime") or info.get("gameCreation"),
                              "queueId": info.get("queueId") or info.get("queue_id"),
                              "gameLength": int(float(info.get("game_length") or 0))})
    except Exception:  # noqa: BLE001
        return None, {}
    return rec, names


def _tft_lobby_hold_until():
    try:
        with open(TFT_LOBBY_HOLD_PATH, encoding="utf-8") as f:
            return float((f.read() or "0").strip() or 0)
    except Exception:  # noqa: BLE001
        return 0.0


def _tft_lobby_hold(sec):
    """로비 CDN 이 429 면 그 시간(최대 2시간) 동안 로비 수집을 쉰다 — 한도를 더 파지 않게."""
    try:
        until = time.time() + max(60.0, min(7200.0, float(sec)))
        with open(TFT_LOBBY_HOLD_PATH, "w", encoding="utf-8") as f:
            f.write(str(int(until)))
    except Exception:  # noqa: BLE001
        pass


def _mt_lobbies(mids, urls, deadline):
    """로비 여러 판을 동시에 받는다 — 반환: ({matchId(str): 레코드}, {puuid: [이름, 태그]}).
    Cloudflare 한도 때문에 한 번에 2개씩만, 429 가 나오면 그 자리에서 멈춘다."""
    import requests
    lobs, names = {}, {}
    if not mids or _tft_lobby_hold_until() > time.time():
        return lobs, names
    stop = [False]

    def one(mid):
        if stop[0]:
            return mid, None, {}
        s = requests.Session()
        try:
            rec, nm = _mt_lobby(s, mid,
                                urls.get(mid) or ("https://matches3.metatft.com/KR_%d.json" % mid), deadline)
            if rec is None and _tft_lobby_hold_until() > time.time():
                stop[0] = True          # 429 — 나머지 요청은 보내지 않는다
            return mid, rec, nm
        finally:
            s.close()

    ex = ThreadPoolExecutor(max_workers=min(2, len(mids)))
    try:
        for f in as_completed([ex.submit(one, m) for m in mids], timeout=max(0.4, deadline - time.time())):
            try:
                mid, rec, nm = f.result()
            except Exception:  # noqa: BLE001
                continue
            if rec:
                lobs[str(mid)] = rec
            if nm:
                names.update(nm)
    except FuturesTimeoutError:
        pass
    finally:
        ex.shutdown(wait=False)
    return lobs, names


def _tft_names_add(pairs):
    """로비가 함께 준 닉네임을 puuid 표(tft_players.json)에 더한다 — 외부인 이름을 따로 조회하지 않는다."""
    if not pairs:
        return
    try:
        with LOCK:
            try:
                with open(TFT_PLAYERS_PATH, encoding="utf-8") as f:
                    tbl = json.load(f) or {}
            except Exception:  # noqa: BLE001
                tbl = {}
            changed = False
            for pu, nt in pairs.items():
                if pu and nt and nt[0] and pu not in tbl:
                    tbl[pu] = nt
                    changed = True
            if changed:
                tmp = TFT_PLAYERS_PATH + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(tbl, f, ensure_ascii=False, separators=(",", ":"))
                os.replace(tmp, TFT_PLAYERS_PATH)
    except Exception:  # noqa: BLE001
        pass


def _tft_lobby_rec(mt):
    """한 판의 로비 8명 — 등수·puuid·레벨·탈락 라운드·골드·시너지·기물."""
    rows = []
    for p in mt.get("participants") or []:
        try:
            rows.append([int(p.get("placement") or 0), p.get("puuid") or "",
                         int(p.get("level") or 0), int(p.get("lastRound") or 0),
                         int(p.get("goldLeft") or 0),
                         _tft_traits(p), _tft_units(p)])
        except Exception:  # noqa: BLE001
            continue
    rows.sort(key=lambda r: r[0] or 99)
    return {"t": int(mt.get("gameCreatedAt") or 0), "q": int(mt.get("queueId") or 0),
            "g": int(mt.get("gameLength") or 0), "p": rows}


def _tft_one(session, m, season, deadline, prev, names):
    """계정 하나의 시즌 리그 + 최근 판 + 그 판들의 로비. 실패하면 None(지난 캐시를 그대로 둔다)."""
    slug = _tft_slug(m)
    try:
        d = _tft_get(session, f"{TFT_API}/summoners/kr/{slug}/leagues?season={season}", deadline)
    except Exception:  # noqa: BLE001
        return None
    if d is None:                       # 404 — 롤체를 한 번도 안 한 계정
        return {"state": 0, "at": time.time(), "leagues": [], "matches": []}, {}
    out = {"state": 1, "at": time.time(), "leagues": [], "puuid": prev.get("puuid")}
    for L in (d.get("summonerLeagues") or []):
        try:
            plays = int(L.get("plays") or 0)
        except Exception:  # noqa: BLE001
            plays = 0
        try:
            tops = int(L.get("tops") or 0)
        except Exception:  # noqa: BLE001
            tops = 0
        try:
            lp = int(L.get("leaguePoints") or 0)
        except Exception:  # noqa: BLE001
            lp = 0
        out["leagues"].append({"q": L.get("queue") or "", "tier": (L.get("tier") or "").upper(),
                               "rank": (L.get("rank") or "").upper(), "lp": lp,
                               "plays": plays, "tops": tops})
    try:
        md = _tft_get(session, f"{TFT_API}/summoners/kr/{slug}/matches"
                              f"?season={season}&page=1&queueId=0&size={TFT_PAGE}", deadline)
    except Exception:  # noqa: BLE001
        out["matches"] = prev.get("matches") or []       # 리그는 새 값, 판은 지난 값
        return out, {}
    raw = (md or {}).get("matches") or []
    if not raw:
        out["matches"] = []
        out["state"] = 1 if out["leagues"] else 0
        return out, {}
    puuid = prev.get("puuid")
    if not puuid:                       # 참가자 중 '나'를 가리려면 puuid 가 필요하다 (한 번만 받는다)
        try:
            sd = _tft_get(session, f"{TFT_API}/summoners/kr/{slug}?season={season}", deadline)
            puuid = ((sd or {}).get("summoner") or {}).get("puuid")
        except Exception:  # noqa: BLE001
            puuid = None
    out["puuid"] = puuid
    rows, lobbies = [], {}
    for mt in raw:
        part = None
        for p in mt.get("participants") or []:
            if puuid and p.get("puuid") == puuid:
                part = p
                break
        if part is None:
            continue
        try:
            rows.append({"id": int(mt.get("matchId") or 0), "at": int(mt.get("gameCreatedAt") or 0),
                         "q": int(mt.get("queueId") or 0), "p": int(part.get("placement") or 0),
                         "lv": int(part.get("level") or 0), "lr": int(part.get("lastRound") or 0),
                         "g": int(mt.get("gameLength") or 0),
                         "t": _tft_traits(part), "u": _tft_units(part)})
            mid = int(mt.get("matchId") or 0)
            if mid:
                lobbies[str(mid)] = _tft_lobby_rec(mt)
        except Exception:  # noqa: BLE001
            continue
    out["matches"] = rows
    out["state"] = 1 if rows else (1 if out["leagues"] else 0)
    return out, lobbies


def _tft_worker(m, season, deadline, prev, names, source=None):
    """계정 하나 수집 — 주 경로는 MetaTFT, 예비 경로는 롤체지지(tft.dakgg.io).
    둘 다 (계정 레코드, 부가 정보) 를 돌려준다: MetaTFT 는 {matchId: 로비 주소}, dakgg 는 로비 레코드."""
    import requests
    s = requests.Session()
    try:
        if (source or TFT_SOURCE) == "metatft":
            return _mt_one(s, m, deadline, prev or {})
        return _tft_one(s, m, season, deadline, prev or {}, names)
    except Exception:  # noqa: BLE001
        return None, {}
    finally:
        s.close()


def _tft_read():
    try:
        with open(TFT_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:  # noqa: BLE001
        return None


def _tft_write(cache):
    try:
        with LOCK:
            tmp = TFT_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(cache, f, ensure_ascii=False)
            os.replace(tmp, TFT_PATH)
    except Exception:  # noqa: BLE001
        pass


def _tft_lobbies_read():
    try:
        with open(TFT_MATCH_PATH, encoding="utf-8") as f:
            return json.load(f) or {}
    except Exception:  # noqa: BLE001
        return {}


def _tft_lobbies_merge(new):
    """새로 받은 로비를 파일에 합치고 최근 TFT_LOBBY_KEEP 판만 남긴다."""
    if not new:
        return
    try:
        with LOCK:
            cur = {}
            try:
                with open(TFT_MATCH_PATH, encoding="utf-8") as f:
                    cur = json.load(f) or {}
            except Exception:  # noqa: BLE001
                cur = {}
            cur.update(new)
            if len(cur) > TFT_LOBBY_KEEP:
                keep = sorted(cur.items(), key=lambda kv: (kv[1] or {}).get("t") or 0, reverse=True)[:TFT_LOBBY_KEEP]
                cur = dict(keep)
            tmp = TFT_MATCH_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(cur, f, ensure_ascii=False)
            os.replace(tmp, TFT_MATCH_PATH)
    except Exception:  # noqa: BLE001
        pass


def _tft_claim(now):
    """지금 롤체 수집을 돌려도 되는지 — 다른 요청이 수집 중이면 겹치지 않게 비켜 준다."""
    try:
        os.close(os.open(TFT_INFLIGHT, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
        return True
    except FileExistsError:
        try:
            if now - os.path.getmtime(TFT_INFLIGHT) > TFT_LEASE:       # 죽은 요청이 남긴 잠금
                os.remove(TFT_INFLIGHT)
                os.close(os.open(TFT_INFLIGHT, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
                return True
        except Exception:  # noqa: BLE001
            pass
        return False
    except Exception:  # noqa: BLE001
        return False


def _tft_release():
    try:
        os.remove(TFT_INFLIGHT)
    except Exception:  # noqa: BLE001
        pass


def _tft_gather(pool, season, deadline, prev, names, source):
    """계정들을 동시에 모은다. 반환: (got, lobbies, urls) — urls 는 MetaTFT 로비 주소 표."""
    got, lobbies, urls = {}, {}, {}
    workers = TFT_MT_WORKERS if source == "metatft" else 4
    ex = ThreadPoolExecutor(max_workers=max(1, min(workers, len(pool))))
    try:
        futs = {}
        for m in pool:
            if time.time() > deadline - 0.6:
                break
            futs[ex.submit(_tft_worker, m, season, deadline, prev.get(m["key"]) or {}, names, source)] = m
        try:
            for f in as_completed(futs, timeout=max(0.3, deadline - time.time())):
                m = futs[f]
                try:
                    r, extra = f.result()
                except Exception:  # noqa: BLE001
                    r, extra = None, {}
                if r is not None:
                    got[m["key"]] = r
                if extra:
                    if source == "metatft":
                        urls.update(extra)          # {matchId: 로비 JSON 주소}
                    else:
                        lobbies.update(extra)       # {matchId(str): 로비 레코드}
        except FuturesTimeoutError:
            pass
    finally:
        ex.shutdown(wait=False)
    return got, lobbies, urls


def _tft_collect(deadline, only=None, season=None):
    """롤체 10계정을 병렬로 모아 tft_cache.json 에 합칩니다. deadline(epoch)이 지나면 거기까지만 쓰고,
    못 받은 계정은 지난 캐시를 그대로 둡니다(절대 빈 값으로 덮지 않는다)."""
    import requests
    old = _tft_read() or {}
    prev = old.get("members") or {}
    season = season or old.get("season") or TFT_SEASON_FALLBACK
    pool = [m for m in TFT_MEMBERS if not only or m["key"] in only]
    names = {"t": {}, "c": {}}

    def _dakgg_names():
        try:
            s0 = requests.Session()
            try:
                return _tft_names(s0, season, deadline)
            finally:
                s0.close()
        except Exception:  # noqa: BLE001
            return {"t": {}, "c": {}}

    if TFT_SOURCE != "metatft":
        names = _dakgg_names()
    else:
        # 0) 먼저 '최신 판을 다시 긁어라'를 10계정 병렬로 걸어 둔다 — lookup 만 부르면 MetaTFT 캐시가
        #    멈춘 채로 와서 새 판이 안 올라온다. 응답이 queued 면 MetaTFT 가 새 판을 받아 둘 시간을
        #    함수 안에서 잠깐(최대 0.85초) 쉰다 — 곧바로 lookup 하면 방금 끝난 판이 빠진다.
        _mt_refresh_all(pool, deadline)
    got, lobbies, urls = _tft_gather(pool, season, deadline, prev, names, TFT_SOURCE)
    used = TFT_SOURCE
    if TFT_SOURCE == "metatft" and not got and time.time() < deadline - 2.5:
        # MetaTFT 가 통째로 막혔을 때만 — 기존 롤체지지 경로로 한 번 더(서비스 전체가 비지 않게)
        names = _dakgg_names()
        got, lobbies, urls = _tft_gather(pool, season, deadline, prev, names, "dakgg")
        used = "dakgg"
    if TFT_SOURCE == "metatft" and urls and got:
        # 우리 2명 이상이 함께한 판만 로비를 새로 받는다 — 처음 보는 판부터 최신순으로 TFT_MT_LOBBY_N 판
        info = {}
        for k, r in got.items():
            for x in (r.get("matches") or []):
                mid = x.get("id")
                if not mid:
                    continue
                at, ks = info.get(mid, (0, set()))
                info[mid] = (max(at, x.get("at") or 0), ks | {k})
        have = _tft_lobbies_read()
        todo = [mid for mid, (at, ks) in sorted(info.items(), key=lambda kv: -kv[1][0])
                if len({TFT_PERSON_OF.get(k, k) for k in ks}) >= 2 and str(mid) not in have][:TFT_MT_LOBBY_N]
        use = {mid: have[str(mid)] for mid in info if str(mid) in have}      # 이미 받아 둔 로비
        if todo and time.time() < deadline - 0.8:
            lobs, nm = _mt_lobbies(todo, urls, deadline)
            if lobs:
                lobbies.update(lobs)
                use.update({int(mid): rec for mid, rec in lobs.items() if str(mid).isdigit()})
                _tft_names_add(nm)
        if use:
            key_of = {r.get("puuid"): k for k, r in got.items() if r.get("puuid")}
            for mid, lob in use.items():
                for row in (lob.get("p") or []):
                    k = key_of.get(row[1]) if len(row) > 1 else None
                    if not k:
                        continue
                    for x in (got[k].get("matches") or []):
                        if str(x.get("id")) == str(mid):
                            # 로비 값으로 채운다 — 시너지 등급(style)과 기물 수는 로비에만 있다
                            x["t"] = row[5] or x.get("t") or ""
                            x["u"] = row[6] or x.get("u") or ""
                            x["lv"] = x.get("lv") or row[2]
                            x["lr"] = x.get("lr") or row[3]
                            break
    if lobbies:
        _tft_lobbies_merge(lobbies)
    if not got:
        return old or None
    members = dict(prev)
    members.update(got)
    cache = {"_ts": time.time(), "season": season, "members": members, "src": used}
    _tft_write(cache)
    return cache


def _tft_touch(deadline=None, max_age=TFT_TTL):
    """롤체 캐시를 필요할 때만 새로 받습니다. 시간이 모자라거나 실패하면 있는 캐시를 그대로 돌려줍니다."""
    cache = _tft_read()
    now = time.time()
    if cache and 0 <= now - (cache.get("_ts") or 0) < max_age:
        return cache
    if deadline is None:
        deadline = now + TFT_BUDGET
    if deadline - now < 0.8:
        _tft_collect_async(now + TFT_BUDGET)   # 이 요청에 쓸 시간이 없으면 뒤에서 받아 둔다
        return cache                      # 남은 시간이 없으면 지난 값으로
    if not _tft_claim(now):
        return cache                      # 다른 요청이 이미 받고 있다
    try:
        return _tft_collect(deadline) or cache
    finally:
        _tft_release()


def _tft_collect_async(deadline):
    """api/load 에 쓸 시간이 없을 때 — 뒤에서 롤체를 받아 둔다(다음 요청·다음 새로고침에 바로 최신)."""
    try:
        if not _tft_claim(time.time()):
            return
    except Exception:  # noqa: BLE001
        return

    def run():
        try:
            _tft_collect(deadline)
        except Exception:  # noqa: BLE001
            pass
        finally:
            _tft_release()

    try:
        threading.Thread(target=run, daemon=True).start()
    except Exception:  # noqa: BLE001
        _tft_release()


def _tft_when(ms):
    """epoch(ms) → KST 'MM-DD HH:MM'"""
    try:
        return datetime.fromtimestamp(ms / 1000.0, KST).strftime("%m-%d %H:%M")
    except Exception:  # noqa: BLE001
        return ""


def _tft_day(ms):
    try:
        return datetime.fromtimestamp(ms / 1000.0, KST).strftime("%Y-%m-%d")
    except Exception:  # noqa: BLE001
        return ""


def _tft_stage(lr):
    """탈락 라운드 번호 → '6-2' (1스테이지는 4라운드, 2스테이지부터 7라운드)"""
    try:
        lr = int(lr)
    except Exception:  # noqa: BLE001
        return ""
    if lr <= 0:
        return ""
    if lr <= 4:
        return "1-%d" % lr
    k = lr - 4
    return "%d-%d" % (2 + (k - 1) // 7, (k - 1) % 7 + 1)


# ---------------------------------------------------------------- 메타덱 (롤체지지)
def _tft_meta_read():
    try:
        with open(TFT_META_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:  # noqa: BLE001
        return None


def _tft_meta_write(obj):
    try:
        with LOCK:
            tmp = TFT_META_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(obj, f, ensure_ascii=False)
            os.replace(tmp, TFT_META_PATH)
    except Exception:  # noqa: BLE001
        pass


def _tft_page_queries(html):
    """롤체지지 페이지의 __NEXT_DATA__ → [(queryKey…, data)] (queryKey 는 문자열 tuple)."""
    m = re.search(r'<script id="__NEXT_DATA__" type="application/json"[^>]*>(.*?)</script>', html, re.S)
    if not m:
        raise ValueError("no next data")
    d = json.loads(m.group(1))
    out = []
    for q in ((d.get("props") or {}).get("pageProps") or {}).get("dehydratedState", {}).get("queries") or []:
        k = q.get("queryKey")
        if isinstance(k, list):
            key = tuple(x if isinstance(x, str) else json.dumps(x, sort_keys=True, ensure_ascii=False) for x in k)
        else:
            key = (str(k),)
        out.append((key, (q.get("state") or {}).get("data") or {}))
    return out


def _tft_q(qs, name):
    for k, v in qs or []:
        if k and k[0] == name:
            return v or {}
    return {}


def _tft_learn_refs(champ_refs, trait_refs, item_refs):
    """참조표의 ingameKey → 정식 key 별칭을 익힌다.
    이번 시즌처럼 아이템·기물 이름이 바뀌어도(보석 건틀릿 → ArcaneGauntlet) 아이콘이 잡히게."""
    for kind, refs in (("ch", champ_refs), ("tr", trait_refs), ("it", item_refs)):
        for x in refs or []:
            ik, k = x.get("ingameKey"), x.get("key")
            if not ik or not k:
                continue
            a, b = _tft_refkey(ik), _tft_refkey(k)
            if a and b and a != b:
                _TFT_ALIAS[kind][a] = b


def _tft_units_str(rows):
    """[(챔피언key, 성급, [아이템key…])] → '칸:성급:아이템.아이템.아이템;…' (화면 기물 표기와 같은 형식)"""
    out = []
    for key, star, items in rows or []:
        cid = _tft_id("ch", key)
        if cid is None:
            continue
        its = []
        for it in (items or [])[:3]:
            iid = _tft_id("it", it)
            if iid is not None:
                its.append(str(iid))
        out.append("%d:%d:%s" % (cid, int(star or 1), ".".join(its)))
    return ";".join(out)


def _tft_traits_str(champ_keys, champ_traits, trait_styles, limit=4):
    """챔피언 목록 → '시너지칸:기물수:등급,…' (등급 높은 순). 참조표로 센 값이라 페이지에서 확인되는 것만 남는다."""
    cnt = {}
    for ck in champ_keys or []:
        for tk in set(champ_traits.get(_tft_refkey(ck)) or []):
            cnt[tk] = cnt.get(tk, 0) + 1
    rows = []
    for tk, n in cnt.items():
        sty = 0
        for st in (trait_styles.get(_tft_refkey(tk)) or []):
            try:
                mn = int(st.get("min") or 0)
            except Exception:  # noqa: BLE001
                mn = 0
            mx = st.get("max")
            try:
                mx = int(mx) if mx is not None else None
            except Exception:  # noqa: BLE001
                mx = None
            if n >= mn and (mx is None or n <= mx):
                sty = max(sty, {"bronze": 1, "silver": 2, "gold": 3, "prismatic": 4}.get(st.get("style"), 1))
        tid = _tft_id("tr", tk)
        if tid is None:
            continue
        rows.append((tid, n, sty))
    rows.sort(key=lambda r: (-r[2], -r[1], r[0]))
    big = [r for r in rows if r[1] >= 2]          # 핵심 시너지부터 — 1기물짜리 곁다리는 뒤로
    return ",".join("%d:%d:%d" % r for r in (big or rows)[:limit])


def _tft_meta_fetch(deadline):
    """롤체지지(lolchess.gg)에서 실제로 확인되는 값만 뽑는다 — 페이지에 없는 값은 만들지 않는다.
    · /meta 의 getGuideDecks: 추천덱 이름·티어·총 코스트·기물(성급·추천 아이템)·시너지·보드 크기
    · /decks 의 metaDeckList(실전 1티어): 이름·레벨·기물(아이템 포함)·시너지·평균 등수·승률·TOP4·픽률
    두 페이지 중 /decks 를 못 받으면 실전 쪽은 예전처럼 구성(챔피언)만이라도 채운다."""
    import requests
    hdr = {"User-Agent": HEADERS["User-Agent"],
           "Accept": "text/html,application/xhtml+xml",
           "Accept-Language": "ko-KR,ko;q=0.9"}

    def page(url, cap):
        left = deadline - time.time()
        if left < 0.8:
            return None
        return requests.get(url, timeout=max(0.8, min(cap, left - 0.3)), headers=hdr).text

    html = page(TFT_META_URL + "?hl=ko", 9.0)
    if html is None:
        raise ValueError("no time")
    qs = _tft_page_queries(html)
    champ_refs = _tft_q(qs, "championRefs")
    trait_refs = _tft_q(qs, "traitsRefs")
    item_refs = _tft_q(qs, "itemRefs")
    _tft_learn_refs(champ_refs.get("champions"), trait_refs.get("traits"), item_refs.get("items"))
    champ_traits = {}
    for c in champ_refs.get("champions") or []:
        for kk in (c.get("key"), c.get("ingameKey")):
            if kk:
                champ_traits[_tft_refkey(kk)] = c.get("traits") or []
    trait_styles = {}
    for t in trait_refs.get("traits") or []:
        for kk in (t.get("key"), t.get("ingameKey")):
            if kk:
                trait_styles[_tft_refkey(kk)] = t.get("styles") or []
    season = None
    for k, v in qs:
        if len(k) > 2 and str(k[2]).startswith("set"):
            season = k[2]
            break
    ex = _tft_q(qs, "getMetaDeckExalted")
    patch = None
    pr = (ex or {}).get("patchRevisions") or []
    if pr:
        patch = pr[0].get("patchVersion")

    # ── 추천덱 (getGuideDecks) ────────────────────────────────────────────
    recipes = []
    for gd in (_tft_q(qs, "getGuideDecks").get("guideDecks") or []):
        slots = sorted(((gd.get("data") or {}).get("slots") or []), key=lambda x: x.get("index") or 0)
        rows, seen = [], set()
        for s in slots:
            ck = s.get("champion")
            if not ck or ck in seen:
                continue
            seen.add(ck)
            rows.append((ck, s.get("star") or 1, s.get("items") or []))
        if len(rows) < 3:
            continue
        u = _tft_units_str(rows[:9])
        if not u:
            continue
        recipes.append({"n": gd.get("name") or "", "t": gd.get("tier") or "",
                        "c": int(gd.get("cost") or 0), "lv": len(rows), "u": u,
                        "tr": _tft_traits_str([r[0] for r in rows], champ_traits, trait_styles)})

    # ── 실전 1티어 (/decks) ───────────────────────────────────────────────
    stats = []
    try:
        html2 = page(TFT_DECKS_URL, 9.0)
        if html2:
            qs2 = _tft_page_queries(html2)
            ms = _tft_q(qs2, "meta-statistics")
            if not patch:                    # /meta 가 패치 값을 안 주면 실전 페이지 패치로
                pr2 = (ms or {}).get("patchRevisions") or []
                if pr2:
                    patch = pr2[0].get("patchVersion")
            _tft_learn_refs(_tft_q(qs2, "championRefs").get("champions"),
                            _tft_q(qs2, "traitsRefs").get("traits"),
                            _tft_q(qs2, "itemRefs").get("items"))
            for d in (((ms.get("metaDeckList") or {}).get("metaDecks")) or []):
                deck = d.get("deck") or {}
                rows = [(c.get("key"), c.get("star") or 1, c.get("items") or [])
                        for c in (deck.get("champions") or [])]
                u = _tft_units_str(sorted(rows, key=lambda r: int(
                    next((c.get("coreRank") or 99 for c in (deck.get("champions") or [])
                          if c.get("key") == r[0]), 99)))[:10])
                if not u:
                    continue
                trs = []
                for t in (deck.get("traits") or []):
                    tid = _tft_id("tr", t.get("key") or "")
                    if tid is None:
                        continue
                    trs.append((tid, int(t.get("numUnits") or 0), int(t.get("style") or 0)))
                trs.sort(key=lambda r: (-r[2], -r[1]))
                trs_big = [r for r in trs if r[1] >= 2]
                plays = int(d.get("plays") or 0)
                if plays < 300:
                    continue
                stats.append({"n": d.get("deckNameKo") or "", "lv": int(deck.get("baseLevel") or 0),
                              "u": u, "tr": ",".join("%d:%d:%d" % r for r in (trs_big or trs)[:4]),
                              "a": round(float(d.get("avgPlacement") or 0), 2),
                              "w": round(float(d.get("winRate") or 0), 1),
                              "tp": round(float(d.get("topRate") or 0), 1),
                              "k": round(float(d.get("pickRate") or 0), 2),
                              "p": plays})
    except Exception:  # noqa: BLE001
        stats = []
    if not stats:      # 실전 페이지를 못 받았을 때 — 구성만이라도 (예전 방식)
        for s in ((ex.get("metaDeckExalted") or {}).get("metaDeckExaltedStats") or [])[:40]:
            champs = []
            for ck in (s.get("keys") or []):
                cid = _tft_id("ch", ck)
                if cid is not None and cid not in champs:
                    champs.append(cid)
            if len(champs) < 3:
                continue
            plays = int(s.get("plays") or 0)
            if plays < 300:
                continue
            stats.append({"n": "", "lv": 0, "u": ";".join("%d:1:" % c for c in champs[:9]), "tr": "",
                              "a": round(float(s.get("avgPlacement") or 0), 2), "w": 0.0, "tp": 0.0,
                              "k": round(float(s.get("pickRate") or 0), 2), "p": plays})

    recipes.sort(key=lambda d: ({'S': 0, 'A': 1, 'B': 2, 'C': 3, 'D': 4}.get(d.get("t") or "", 9), -d.get("c", 0)))
    stats.sort(key=lambda s: (s.get("a") or 9, -(s.get("p") or 0)))
    out = {"_ts": time.time(), "season": season or TFT_SEASON_FALLBACK, "patch": patch,
           "decks": recipes[:10], "stats": stats[:8]}
    _tft_meta_write(out)
    return out


def _tft_meta_touch(deadline=None, max_age=TFT_META_TTL):
    cache = _tft_meta_read()
    now = time.time()
    if cache and 0 <= now - (cache.get("_ts") or 0) < max_age:
        return cache
    if deadline is None:
        deadline = now + TFT_META_BUDGET
    if deadline - now < 1.0:
        return cache
    try:
        os.close(os.open(TFT_META_INFLIGHT, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
    except FileExistsError:
        try:
            if now - os.path.getmtime(TFT_META_INFLIGHT) > 60:
                os.remove(TFT_META_INFLIGHT)
                os.close(os.open(TFT_META_INFLIGHT, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
            else:
                return cache
        except Exception:  # noqa: BLE001
            return cache
    except Exception:  # noqa: BLE001
        return cache
    try:
        return _tft_meta_fetch(deadline) or cache
    except Exception:  # noqa: BLE001
        return cache
    finally:
        try:
            os.remove(TFT_META_INFLIGHT)
        except Exception:  # noqa: BLE001
            pass


def _tft_meta_payload():
    """메타덱 보드에 실을 값 — 페이지에서 확인된 것만.
    d(추천덱): [이름, 티어, 총코스트, 기물('칸:성급:아이템.…;'), 시너지('칸:수:등급,…'), 보드 기물수]
    x(실전 1티어): [이름, 레벨, 기물, 시너지, 평균등수, 승률%, TOP4%, 픽률%, 판수]"""
    c = _tft_meta_read() or {}
    decks = [[d.get("n") or "", d.get("t") or "", d.get("c") or 0, d.get("u") or "",
              d.get("tr") or "", d.get("lv") or 0] for d in (c.get("decks") or [])]
    stats = [[s.get("n") or "", s.get("lv") or 0, s.get("u") or "", s.get("tr") or "",
              s.get("a"), s.get("w"), s.get("tp"), s.get("k"), s.get("p")] for s in (c.get("stats") or [])]
    return {"p": c.get("patch") or "", "s": c.get("season") or TFT_SEASON_FALLBACK,
            "t": int(c.get("_ts") or 0), "d": decks, "x": stats}


# ---------------------------------------------------------------- 성향·칭호
def _tft_title(places, levels=None):
    """최근 판들의 실제 수치로만 칭호를 정한다 (근거는 화면에 함께 적는다)."""
    n = len(places)
    if n < 3:
        return "배치 전"
    first = sum(1 for p in places if p == 1)
    last = sum(1 for p in places if p >= 8)
    top4 = sum(1 for p in places if p <= 4)
    avg = sum(places) / float(n)
    r1, r8, r4 = first / float(n), last / float(n), top4 / float(n)
    lv = (sum(levels) / float(len(levels))) if levels else None
    if r1 >= 0.25 and r8 >= 0.2:
        return "모 아니면 도"
    if lv is not None and lv <= 7.8 and r4 >= 0.5:
        return "리롤파"
    if r1 >= 0.3:
        return "1등 사냥꾼"
    if r4 >= 0.65:
        return "순방 머신"
    if r8 >= 0.35:
        return "8등 단골"
    if avg <= 3.4:
        return "상위권 체질"
    if avg >= 5.6:
        return "하위권 생존자"
    return "평범한 운영파"


# 기물 코스트 — tft.dakgg.io 시즌19 champions 의 cost[0] 표. _TFT_KEYS["ch"] 와 같은 칸 번호이고
# 화면(index.html)의 TFT_COST 와 같은 값이다 (고코스트 비율 계산에 쓴다).
_TFT_COST = [4, 5, 5, 4, 4, 3, 2, 5, 2, 4, 3, 7, 3, 3, 2, 3, 5, 3, 1, 3, 2, 3, 4, 1, 2, 4, 5, 2, 1,
             5, 2, 4, 4, 3, 2, 1, 4, 1, 1, 1, 3, 5, 4, 1, 4, 2, 2, 2, 3, 4, 5, 5, 2, 1, 5, 5, 1, 1,
             1, 1, 1, 1, 1, 5, 2, 7, 1, 5, 2, 2, 2, 3, 2, 2, 2, 1, 4, 7, 7, 3, 3, 5, 1, 5, 4, 3, 2,
             5, 1, 4, 5, 3, 5, 4, 4, 4, 4, 4, 1, 4, 4, 5, 1, 1]


def _tft_units_parse(strv):
    """'칸:성급:아이템.아이템;…' → [(칸, 성급, [아이템칸…])]"""
    out = []
    for part in (strv or "").split(";"):
        if not part:
            continue
        f = part.split(":")
        try:
            cid = int(f[0])
        except Exception:  # noqa: BLE001
            continue
        try:
            star = int(f[1] or 1)
        except Exception:  # noqa: BLE001
            star = 1
        items = []
        for it in (f[2] if len(f) > 2 else "").split("."):
            try:
                items.append(int(it))
            except Exception:  # noqa: BLE001
                pass
        out.append((cid, star, items))
    return out


def _tft_say(avg_lv, s3_rate, hi, r1, r4, r8, avg, n=0):
    """실제 수치로만 만드는 한줄 운영 평가 — 화면에 근거 숫자가 함께 보인다."""
    lv = ("%.1f" % avg_lv).rstrip("0").rstrip(".") if avg_lv else "?"
    if n and n < 3:
        return "아직 %d판 · 평균 %.1f등 (성향은 3판부터 제대로 보입니다)" % (n, avg)
    if avg_lv and avg_lv <= 7.4 and s3_rate >= 0.35:
        if r1 > 0:
            return "Lv.%s에서 3성 리롤 각을 보는 편 · 터지면 1등(%d%%), 말리면 8등(%d%%)" % (
                lv, round(r1 * 100), round(r8 * 100))
        return "Lv.%s에서 3성 리롤 각 · 1등은 아직 없고 8등 %d%%" % (lv, round(r8 * 100))
    if avg_lv and avg_lv >= 8.6 and hi >= 35:
        return "Lv.%s까지 올리는 고밸류 운영 · 보드에 4코스트 이상이 %d%%" % (lv, hi)
    if r1 >= 0.25 and r8 >= 0.2:
        return "한 방 노리는 승부사 · 1등 %d%% / 8등 %d%%" % (round(r1 * 100), round(r8 * 100))
    if r4 >= 0.65:
        return "무리 안 하고 순방 챙기는 타입 · TOP4 %d%%, 8등은 %d%%" % (round(r4 * 100), round(r8 * 100))
    if r8 >= 0.35:
        return "초반이 약한 편 · 8등 %d%%, 평균 %.1f등" % (round(r8 * 100), avg)
    if s3_rate >= 0.5:
        return "3성 사랑꾼 · 최근 판 절반 이상에서 3성 기물을 띄운다"
    return "Lv.%s 평균 운영 · TOP4 %d%% · 평균 %.1f등" % (lv, round(r4 * 100), avg)


def _tft_profile(key, matches):
    """멤버 한 명의 최근 판 성향 — 등수·레벨·3성·고코스트 비율·최애 시너지·애용 기물까지 실제 기록으로."""
    got = [x for x in matches if x.get("p")]
    got.sort(key=lambda x: -(x.get("at") or 0))
    use = got[:TFT_PROFILE_N]
    if not use:
        return None
    places = [x["p"] for x in use]
    levels = [x.get("lv") or 0 for x in use if x.get("lv")]
    dist = [0] * 8
    for p in places:
        if 1 <= p <= 8:
            dist[p - 1] += 1
    syn, champ = {}, {}
    units_n = hi_n = 0
    games3 = 0
    for x in use:
        for part in (x.get("t") or "").split(","):
            if not part:
                continue
            f = part.split(":")
            try:
                sid = int(f[0])
            except Exception:  # noqa: BLE001
                continue
            syn[sid] = syn.get(sid, 0) + 1
        three = False
        for cid, star, _items in _tft_units_parse(x.get("u")):
            champ[cid] = champ.get(cid, 0) + 1
            units_n += 1
            if star >= 3:
                three = True
            if 0 <= cid < len(_TFT_COST) and _TFT_COST[cid] >= 4:
                hi_n += 1
        if three:
            games3 += 1
    top = sorted(syn.items(), key=lambda kv: (-kv[1], kv[0]))[:3]
    topc = sorted(champ.items(), key=lambda kv: (-kv[1], kv[0]))[:2]
    n = len(use)
    avg = sum(places) / float(n)
    r1 = sum(1 for p in places if p == 1) / float(n)
    r4 = sum(1 for p in places if p <= 4) / float(n)
    r8 = sum(1 for p in places if p >= 8) / float(n)
    avg_lv = round(sum(levels) / float(len(levels)), 1) if levels else 0
    hi = round(100.0 * hi_n / units_n) if units_n else 0
    return {"k": key, "ti": _tft_title(places, levels),
            "sy": ",".join("%d:%d" % (sid, cnt) for sid, cnt in top),
            "ch": ",".join("%d:%d" % (cid, cnt) for cid, cnt in topc),
            "ds": ",".join(str(v) for v in dist),
            "a": round(avg, 1), "n": n,
            "t4": sum(1 for p in places if p <= 4), "w1": sum(1 for p in places if p == 1),
            "lv": avg_lv, "s3": games3, "hi": hi,
            "say": _tft_say(avg_lv, games3 / float(n), hi, r1, r4, r8, avg, n)}


def _tft_lobby_out(mid, lob, names, member_puuid, tier_of):
    """로비 레코드 → 화면용. puuid 는 닉네임(모르면 '외부인')과 우리 멤버 표시로 바꾼다."""
    rows = []
    for r in lob.get("p") or []:
        pu = r[1] or ""
        nm, tag = (names.get(pu) or ["", ""])[:2]
        key = member_puuid.get(pu)
        if not key:
            # 예전에 받아 둔 로비(롤체지지 경로)는 puuid 가 지금 계정 값과 다르다 — 닉네임#태그로 다시 찾는다
            key = TFT_MEMBER_BY_FULL.get(((nm or "") + "#" + (tag or "")).lower())
        if key:
            m = TFT_MEMBER_BY_KEY.get(key)
            nm = nm or (m or {}).get("name") or ""
            tag = tag or (m or {}).get("tag") or ""
            tname = tier_of.get(key) or ""
        else:
            tname = ""
        rows.append([r[0], nm, tag, tname, r[2], _tft_stage(r[3]), r[5], r[6], r[4], key])
    return {"id": mid, "g": lob.get("g") or 0, "q": lob.get("q") or 0,
            "d": _tft_when(lob.get("t") or 0), "p": rows}


def _tft_resolve_names(puuids, budget=4.0):
    """모르는 참가자의 닉네임을 롤체지지 API 에서 받아 puuid 표에 남긴다 (한 번 받으면 계속)."""
    import requests
    try:
        with open(TFT_PLAYERS_PATH, encoding="utf-8") as f:
            tbl = json.load(f) or {}
    except Exception:  # noqa: BLE001
        tbl = {}
    todo = [p for p in dict.fromkeys(puuids) if p and p not in tbl][:8]
    if not todo:
        return tbl
    end = time.time() + max(0.5, budget)
    sess = requests.Session()
    try:
        for pu in todo:
            if time.time() > end:
                break
            try:
                r = sess.get(f"https://tft.dakgg.io/api/v1/summoners/kr/{urllib.parse.quote(pu, safe='')}",
                             timeout=max(0.8, min(3.0, end - time.time())),
                             headers={"User-Agent": HEADERS["User-Agent"], "Accept": "application/json"})
                if r.status_code == 200:
                    s = ((r.json() or {}).get("summoner") or {})
                    if s.get("gameName"):
                        tbl[pu] = [s.get("gameName") or "", s.get("tagLine") or ""]
            except Exception:  # noqa: BLE001
                continue
    finally:
        sess.close()
    try:
        with LOCK:
            tmp = TFT_PLAYERS_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(tbl, f, ensure_ascii=False)
            os.replace(tmp, TFT_PLAYERS_PATH)
    except Exception:  # noqa: BLE001
        pass
    return tbl


def _tft_member_puuids(mem):
    return {(d.get("puuid") or ""): k for k, d in (mem or {}).items() if d.get("puuid")}


def _tft_tiers(mem):
    """멤버 key → '실버 II' (시즌 리그 값)."""
    return {k: _tft_tier_name((d.get("leagues") or [{}])[0].get("tier") or "",
                              (d.get("leagues") or [{}])[0].get("rank") or "")
            for k, d in (mem or {}).items() if d.get("leagues")}


TFT_TIER_KO = {"IRON": "아이언", "BRONZE": "브론즈", "SILVER": "실버", "GOLD": "골드",
               "PLATINUM": "플래티넘", "EMERALD": "에메랄드", "DIAMOND": "다이아",
               "MASTER": "마스터", "GRANDMASTER": "그랜드마스터", "CHALLENGER": "챌린저"}


def _tft_tier_name(tier, rank):
    if not tier:
        return ""
    return (TFT_TIER_KO.get(tier, tier) + (" " + rank if rank else "")).strip()


def _tft_squad_read():
    """우리 2명 이상이 같은 판에서 만난 기록(tft_squad_history.json).
    계정별 최근 10판에서 밀려나도 '최근 함께한 판'과 평균 등수가 남게 하려고 따로 쌓는다."""
    try:
        with open(TFT_SQUAD_PATH, encoding="utf-8") as f:
            d = json.load(f)
        if isinstance(d, dict) and isinstance(d.get("matches"), dict):
            return d["matches"]
    except Exception:  # noqa: BLE001
        pass
    return {}


def _tft_shared_games(mem, lobbies):
    """match_id → {at, q, g, p: {key: {p, lv, lr, t, u}}} — 우리 롤체 계정 중 '사람' 2명 이상이 같은 판에서 만난 경기만.
    계정별 최근 판(matches)과 로비 기록(tft_matches.json)을 모두 본다 — 한쪽에만 남아 있어도 잡는다."""
    out = {}

    def slot(mid, at, q, gl):
        g = out.get(mid)
        if not g:
            g = out[mid] = {"at": 0, "q": 0, "g": 0, "p": {}}
        if at and not g["at"]:
            g["at"] = int(at)
        if q and not g["q"]:
            g["q"] = int(q)
        if gl and not g["g"]:
            g["g"] = int(gl)
        return g

    for k, d in (mem or {}).items():
        for x in (d.get("matches") or []):
            mid = str(x.get("id") or "")
            if not mid or not x.get("p"):
                continue
            g = slot(mid, x.get("at"), x.get("q"), x.get("g"))
            g["p"][k] = {"p": int(x.get("p") or 0), "lv": int(x.get("lv") or 0),
                         "lr": int(x.get("lr") or 0), "t": x.get("t") or "", "u": x.get("u") or ""}
    mp = _tft_member_puuids(mem)
    for mid, lob in (lobbies or {}).items():
        if not lob:
            continue
        g = None
        for r in (lob.get("p") or []):
            k = mp.get(r[1]) if len(r) > 1 else None
            if not k:
                continue
            if g is None:
                g = slot(str(mid), lob.get("t"), lob.get("q"), lob.get("g"))
            if not g["p"].get(k) or not g["p"][k].get("p"):
                g["p"][k] = {"p": int(r[0] or 0), "lv": int(r[2] or 0),
                             "lr": int(r[3] or 0), "t": r[5] or "", "u": r[6] or ""}
    # 우리 사람이 둘 이상 남은 판만 — 혼자 돌린 판은 물론, 한 사람의 계정 둘이 같이 돈 판도 집계하지 않는다
    # (계정 수가 아니라 사람(TFT_PERSON_OF) 수로 센다 — 박세현 본캐·부캐가 같은 판에 있어도 1명)
    return {mid: g for mid, g in out.items()
            if len({TFT_PERSON_OF.get(k, k) for k, v in g["p"].items() if v.get("p")}) >= 2}


def _tft_squad_remember(shared):
    """함께한 판을 누적 파일에 합치고, 합친 전체(지난 판 + 이번 판)를 돌려준다.
    이미 있는 판은 빈 칸만 채운다 — 나중에 다른 멤버가 확인되면 등수·덱을 보탠다."""
    try:
        with LOCK:
            old = _tft_squad_read()
            changed = False
            for mid, g in (shared or {}).items():
                cur = old.get(mid)
                if not cur:
                    old[mid] = {"at": (g or {}).get("at") or 0, "q": (g or {}).get("q") or 0,
                                "g": (g or {}).get("g") or 0,
                                "p": {k: v for k, v in ((g or {}).get("p") or {}).items()}}
                    changed = True
                    continue
                cur.setdefault("p", {})
                for k, v in ((g or {}).get("p") or {}).items():
                    if not cur["p"].get(k) or not cur["p"][k].get("p"):
                        cur["p"][k] = v
                        changed = True
                for f in ("at", "q", "g"):
                    if not cur.get(f) and (g or {}).get(f):
                        cur[f] = g[f]
                        changed = True
            if changed:
                if len(old) > TFT_SQUAD_MAX:
                    keep = sorted(old.items(), key=lambda kv: -(((kv[1] or {}).get("at")) or 0))[:TFT_SQUAD_MAX]
                    old = dict(keep)
                tmp = TFT_SQUAD_PATH + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump({"_v": 1, "matches": old}, f, ensure_ascii=False, separators=(",", ":"))
                os.replace(tmp, TFT_SQUAD_PATH)
            return old
    except Exception:  # noqa: BLE001
        return _tft_squad_read()


def _tft_payload():
    """화면에 실을 롤체 요약 — 64KB 한도 때문에 필요한 값만 배열·문자열로 짧게 담는다.
    r: [key, tier, rank, lp, plays, tops, queue, avg, wins, last3, state, n]
    m: [key, 등수, 큐, epoch(ms), 스테이지, 경기초, 레벨, 시너지, 기물, matchId, 함께한 인원, [[key, 등수]...]]
       — 우리 '사람' 2명 이상이 같은 판에서 만난 경기만, 한 판에 카드 한 장(대표 = 그 판에서 가장 잘한 멤버)
       — 함께한 인원은 계정이 아니라 사람 수, [[key, 등수]]도 사람 한 명당 한 줄
    w: [key, epoch(ms), 시너지, 기물, 레벨, 큐]
    u: [key, 칭호, 시너지, 애용기물, 분포, 평균등수, 판수, TOP4, 1등, 평균레벨, 3성 판수, 고코스트%, 한줄평]
    k: {p: 패치, d: [이름, 티어, 비용, 기물], x: [{u,p,w,a,k}]}
    t: [[key, 평균 등수, 판수, 1등, TOP4, "최근 등수들"]] — '오늘의 성적'. 오늘(KST) 우리 사람 2명 이상이
       함께한 판에 들어온 계정만, 평균 등수가 낮은(좋은) 순. m(최근 매치)이 10판까지만 담아 오늘 판이
       잘리는 날에도 오늘 성적은 이 배열로 온전히 센다.
    a: [[key, 사람, 닉네임, 태그]] — 롤체 전용 계정표(10계정). 협곡 members 에 없는 계정이 있다
    L: {matchId: {id, g, q, d, p: [[등수, 이름, 태그, 티어, 레벨, 스테이지, 시너지, 기물, 골드, 멤버key]]}}"""
    cache = _tft_read() or {}
    mem = cache.get("members") or {}
    day = today_kst()
    rows, feed, decks, prof = [], [], [], []
    played_today, today_n = set(), 0
    for m in TFT_MEMBERS:
        d = mem.get(m["key"]) or {}
        st = 2 if not d else (0 if d.get("state") == 0 else 1)
        matches = d.get("matches") or []
        leagues = d.get("leagues") or []
        if not leagues:
            recent = matches[:3]
            avg = round(sum(x["p"] for x in recent) / len(recent), 1) if recent else None
            rows.append([m["key"], None, None, None, 0, 0, "", avg,
                         sum(1 for x in matches if x["p"] == 1) if matches else None,
                         ",".join(str(x["p"]) for x in recent), st, len(matches)])
        for L in leagues:
            qk = TFT_LEAGUE_KO.get(L.get("q") or "", "랭크")
            same = [x for x in matches if TFT_QUEUE_KO.get(x.get("q"), "") == qk]
            use = same or matches
            recent = use[:3]
            avg = round(sum(x["p"] for x in use) / len(use), 1) if use else None
            wins = sum(1 for x in use if x["p"] == 1) if use else None
            rows.append([m["key"], L.get("tier") or None, L.get("rank") or None, L.get("lp") or 0,
                         L.get("plays") or 0, L.get("tops") or 0, qk, avg, wins,
                         ",".join(str(x["p"]) for x in recent), st, len(use)])
        for x in matches:
            if _tft_day(x["at"]) == day:
                played_today.add(m["key"])
                today_n += 1
        try:
            p = _tft_profile(m["key"], matches)
            if p:
                prof.append([p["k"], p["ti"], p["sy"], p["ch"], p["ds"], p["a"], p["n"], p["t4"], p["w1"],
                             p["lv"], p["s3"], p["hi"], p["say"]])
        except Exception:  # noqa: BLE001
            pass
    # ── 우리 2명 이상이 같은 판(match_id)에서 만난 기록만 ───────────────────────
    # 혼자 돌린 판은 '오늘의 롤체의 신'·'운이 없다 운이'에도, 최근 매치 목록에도 세지 않는다.
    try:
        lob_all = _tft_lobbies_read() or {}
        shared = _tft_squad_remember(_tft_shared_games(mem, lob_all))
        # 누적 파일에 예전에 남은 '한 사람의 계정 둘만 있던 판'이 있으면 화면에는 싣지 않는다
        # (계정 수가 아니라 사람 수로 세는 규칙 — 파일은 그대로 둔다)
        shared = {mid: g for mid, g in shared.items()
                  if len({TFT_PERSON_OF.get(k, k) for k, v in ((g or {}).get("p") or {}).items()
                          if v.get("p")}) >= 2}
    except Exception:  # noqa: BLE001
        lob_all, shared = {}, {}

    def _by_day(day_only):
        """key → [(epoch, 등수)] 최신순 — 우리가 같은 판에서 만난 기록만."""
        out = {}
        for mid, g in shared.items():
            if day_only and _tft_day((g or {}).get("at")) != day:
                continue
            for k, v in ((g or {}).get("p") or {}).items():
                if v.get("p"):
                    out.setdefault(k, []).append(((g or {}).get("at") or 0, v["p"]))
        for arr in out.values():
            arr.sort(key=lambda t: -t[0])
        return out

    # 최근 매치 — 같은 판에 우리가 여럿이면 카드 한 장으로 묶고, 그 판에서 가장 잘한 멤버의 덱을 대표로 보여준다.
    # '몇 명 함께'는 계정 수가 아니라 사람 수 — 박세현 본캐·부캐가 같이 돈 판은 한 줄로 줄여 1명으로 보여준다.
    for mid, g in sorted(shared.items(), key=lambda kv: -(((kv[1] or {}).get("at")) or 0)):
        ps = [(k, v) for k, v in (((g or {}).get("p")) or {}).items() if v.get("p")]
        if len(ps) < 2:
            continue
        ps.sort(key=lambda kv: (kv[1]["p"], -(kv[1].get("lv") or 0)))
        mates = []                     # 사람 한 명당 한 줄(그 사람 계정 중 가장 잘한 등수)
        seen = set()
        for k, v in ps:
            who = TFT_PERSON_OF.get(k, k)
            if who in seen:
                continue
            seen.add(who)
            mates.append([k, v["p"]])
        rk, rep = ps[0]
        feed.append([rk, rep["p"], TFT_QUEUE_KO.get((g or {}).get("q"), "롤체"), int((g or {}).get("at") or 0),
                     _tft_stage(rep.get("lr")), int((g or {}).get("g") or 0), int(rep.get("lv") or 0),
                     rep.get("t") or "", rep.get("u") or "", str(mid), len(mates), mates])
        if len(feed) >= TFT_FEED:
            break
    # 1등 덱 박제관 — 오늘(KST) 우리가 2명 이상 함께한 판에서 1등만 (자정이 지나면 새 날 0판부터)
    for mid, g in shared.items():
        if _tft_day((g or {}).get("at")) != day:
            continue
        for k, v in (((g or {}).get("p")) or {}).items():
            if v.get("p") != 1:
                continue
            decks.append([k, int((g or {}).get("at") or 0), v.get("t") or "", v.get("u") or "",
                          int(v.get("lv") or 0), TFT_QUEUE_KO.get((g or {}).get("q"), "롤체")])
    decks.sort(key=lambda i: -(i[1] or 0))
    decks = decks[:TFT_WIN_DECKS]

    today_map = _by_day(True)          # 오늘( KST ) 2인 이상이 함께한 판
    all_map = _by_day(False)           # 쌓아 둔 기록까지 포함한 최근 함께한 판

    # 오늘의 성적 — 오늘 함께한 판에 실제로 들어온 계정별 성적(오늘 안 한 멤버는 행이 없다).
    #   순서: 평균 등수 낮은 순 → 같으면 판수 많은 순 → 1등 많은 순.
    #   등수 칩은 최근 판부터 TFT_TODAY_CHIPS개만 싣는다(그 이상은 화면에서 +N).
    today_rows = []
    for k, arr in today_map.items():
        ps = [p for _, p in arr if p]
        if not ps:
            continue
        n = len(ps)
        today_rows.append([k, round(sum(ps) / float(n), 1), n,
                           sum(1 for p in ps if p == 1), sum(1 for p in ps if p <= 4),
                           ",".join(str(p) for p in ps[:TFT_TODAY_CHIPS])])
    today_rows.sort(key=lambda r: (r[1], -r[2], -r[3], r[0]))

    def _avg(mapping):
        return {k: (round(sum(p for _, p in arr) / float(len(arr)), 1), len(arr)) for k, arr in mapping.items() if arr}

    def _best_worst(avg, sc, src):
        if len(avg) < 2:
            return None, None
        keys = list(avg.keys())
        bk = min(keys, key=lambda k: (avg[k][0], -avg[k][1]))
        wk = max(keys, key=lambda k: (avg[k][0], -avg[k][1]))

        def pack(k):
            return {"k": k, "a": avg[k][0], "n": avg[k][1], "sc": sc,
                    "l": ",".join(str(p) for _, p in (src.get(k) or [])[:3])}
        return pack(bk), pack(wk)

    best, worst = _best_worst(_avg(today_map), "today", today_map)
    if best is None:                   # 오늘은 2명 이상 함께한 판이 없음 — 최근 함께한 판으로 대신하고 그렇게 적는다
        recent_map = {k: arr[:5] for k, arr in all_map.items() if arr}
        best, worst = _best_worst(_avg(recent_map), "recent", recent_map)

    # 서열표 — 순수 티어 → (같은 티어면) 로마 숫자(I~IV) → LP 내림차순. 티어 없는 계정은 맨 아래.
    #   승률·평균 등수는 순서에 쓰지 않는다 (화면에 참고용으로만 적는다).
    rows.sort(key=lambda r: (-(TFT_TIER_IX.get(r[1] or "", 0)),
                             (TFT_ROMAN.get((r[2] or "").upper(), 0) if r[1] else 0),
                             -(r[3] or 0), 0 if (r[6] or "") == "랭크" else 1, -(r[4] or 0)))

    # 최근 판 로비 — 보기 전용 링크에서도 펼쳐 볼 수 있게 몇 판만 함께 싣는다
    lobbies = {}
    try:
        mp = _tft_member_puuids(mem)
        tiers = _tft_tiers(mem)
        all_lob = lob_all
        picked = []
        for it in feed:
            mid = it[9] if len(it) > 9 else ""
            if mid and mid not in picked and all_lob.get(mid):
                picked.append(mid)
            if len(picked) >= TFT_LOBBY_EMBED:
                break
        names = {}
        if picked:
            names = _tft_resolve_names([r[1] for mid in picked
                                        for r in ((all_lob.get(mid) or {}).get("p") or [])],
                                       budget=2.2)
        for mid in picked:
            lob = all_lob.get(mid)
            if lob:
                lobbies[mid] = _tft_lobby_out(mid, lob, names, mp, tiers)
    except Exception:  # noqa: BLE001
        lobbies = {}

    return {"s": cache.get("season") or TFT_SEASON_FALLBACK, "d": day,
            "b": best, "x": worst, "r": rows, "m": feed, "t": today_rows,
            "w": decks, "u": prof, "k": _tft_meta_payload(), "L": lobbies,
            # a: 롤체 탭이 쓰는 계정표 [key, 사람, 닉네임, 태그] — 협곡 payload(state.data.members)에는
            #    없는 롤체 전용 계정(sehyun2)이 있어서 화면은 이 표로 이름·링크를 그린다.
            "a": [[m["key"], m["real"], m["name"], m["tag"]] for m in TFT_MEMBERS],
            "c": {"g": today_n, "p": len(played_today),
                  "t": sum(1 for g in shared.values() if _tft_day((g or {}).get("at")) == day),
                  "w": len({TFT_PERSON_OF.get(k, k) for k in today_map})}}


def _tft_match_id_for(mem, key, at):
    """멤버·시각으로 그 판의 matchId 를 찾는다 (피드 항목 → 로비 연결)."""
    for x in ((mem.get(key) or {}).get("matches") or []):
        if x.get("at") == at:
            return str(x.get("id") or "")
    return ""


def _comp_payload():
    """필승조합 탭의 재료 — 누적 기록(squad_history.json) + 상세 캐시에서 **요약만** 뽑는다.

    · 9계정 각각의 라인별 (판, 승)과 라인별 주력 챔프 TOP 2
      — 상세의 진영 5칸 순서가 실제 라인 순서(탑·정글·미드·원딜·서폿)라는 점을 쓴다.
        (인게임 스카우팅이 LANE_BY_SLOT 으로 쓰는 것과 같은 규칙 — 강타가 항상 2번째 칸인 걸 41판에서 확인)
    · 사람 단위 듀오·트리오·4인·5인 조합의 (판, 승) — 계정이 둘인 사람은 한 사람으로 센다
    라인 정보가 없는 판(칼바람 등)은 라인·챔프 집계에서 뺀다. 원시 상세는 싣지 않는다 — api/load 60KB 한도.
    """
    games, _tries = _read_history()
    details = _read_cache().get("details") or {}
    persons = []
    for m in MEMBERS:
        if m["real"] not in persons:
            persons.append(m["real"])
    pid = {r: i for i, r in enumerate(persons)}
    acct = {m["key"]: {"l": [[0, 0] for _ in LANE_NAMES], "c": [{} for _ in LANE_NAMES]} for m in MEMBERS}
    cmb = {2: {}, 3: {}, 4: {}, 5: {}}
    days = set()
    n = 0
    for gid, g in sorted((games or {}).items(), key=lambda kv: (kv[1] or {}).get("ts") or ""):
        if not isinstance(g, dict):
            continue
        if any(x in (g.get("queue") or "") for x in COMP_NO_LANE):
            continue
        n += 1
        day = g.get("day") or (g.get("ts") or "")[:10]
        if day:
            days.add(day)
        win = 1 if g.get("win") else 0
        players = (details.get(gid) or {}).get("players") or []
        ally = next((p.get("team") for p in players if p.get("me")), None)
        lane_of = {}
        if ally:
            group = [p for p in players if p.get("team") == ally]
            if len(group) == 5:
                for i, p in enumerate(group):
                    lane_of[((p.get("name") or "") + "#" + (p.get("tag") or "")).lower()] = i
        members = set()
        for r in g.get("allies") or []:
            who = r.get("who")
            if not who or who not in acct:
                continue
            members.add(who)
            i = lane_of.get(((r.get("name") or "") + "#" + (r.get("tag") or "")).lower())
            if r.get("pos") in LANE_NAMES:          # 새로 쌓이는 기록은 pos 를 직접 들고 있다
                i = LANE_NAMES.index(r["pos"])
            if i is None or i >= len(LANE_NAMES):
                continue                            # 상세가 없어 라인을 모르는 판 — 라인 집계에서만 빠진다
            st = acct[who]["l"][i]
            st[0] += 1
            st[1] += win
            if r.get("cid"):
                c = acct[who]["c"][i].setdefault(int(r["cid"]), [r.get("champ") or "?", 0, 0])
                c[1] += 1
                c[2] += win
        people = sorted({pid.get(PERSON_OF.get(k, k)) for k in members
                         if pid.get(PERSON_OF.get(k, k)) is not None})
        for size in (2, 3, 4, 5):
            if len(people) < size:
                continue
            for combo in itertools.combinations(people, size):
                st = cmb[size].setdefault(combo, [0, 0])
                st[0] += 1
                st[1] += win

    out = {"basis": {"g": n, "d": len(days),
                     "from": min(days) if days else None, "to": max(days) if days else None},
           "lanes": list(LANE_NAMES), "pl": persons, "min": COMP_MIN_COMBO,
           "acct": {}, "c2": [], "c3": [], "c4": [], "c5": []}
    for key, box in acct.items():
        if not any(l[0] for l in box["l"]):
            continue                                # 그 계정으로 함께 뛴 판이 없으면 싣지 않는다
        champs = []
        for lane_box in box["c"]:
            top = sorted(lane_box.items(), key=lambda kv: (-kv[1][1], -kv[1][2], kv[1][0]))[:2]
            champs.append([[cid, d[0], d[1], d[2]] for cid, d in top])
        out["acct"][key] = {"p": pid.get(PERSON_OF.get(key)), "l": box["l"], "c": champs}
    for size, combos in cmb.items():
        rows = []
        for combo, st in combos.items():
            if size == 2 and st[0] < 1:
                continue
            rows.append(list(combo) + [st[0], st[1]])
        rows.sort(key=lambda r: (-(r[-2] and r[-1] / r[-2] or 0), -r[-2], r[:size]))
        out["c%d" % size] = rows
    return out


def _load_payload(data, budget=None, uid=None):
    """전적 + 카드·뉴스·패치를 한 JSON 으로. 한글은 그대로(ensure_ascii=False) 써서 64KB 안에 든다.
    budget(초)을 넘기면 일정·레이더가 네트워크를 타는 시간을 그 안으로 줄인다 (api/load 가 갱신까지
    돌린 뒤 남은 시간에 맞춰 부를 때) — 캐시가 신선하면 둘 다 기다리지 않아 그대로 즉시 돌아온다."""
    if budget is None:
        # 예산을 안 받은 호출 — 그래도 요청 한도에 걸리지 않게 작게 잡는다
        esp_wait, live_budget = 1.2, 1.2
    else:
        esp_wait = max(0.0, min(2.0, budget * 0.5))
        live_budget = max(0.0, min(2.0, budget - esp_wait))
    payload = _payload(data, uid)
    try:
        # 필승조합 — 누적 기록에서 센 라인·조합 요약만(수 KB). 보기 전용(공유) 링크에서도 이 탭이 그대로 뜬다.
        payload["comp"] = _comp_payload()
    except Exception:  # noqa: BLE001
        pass          # 못 만들면 탭은 '기록이 쌓이면 나옵니다' 안내만 보여준다
    try:
        # 롤체(TFT) 모드도 같은 초기 데이터에 실어 보낸다 — 보기 전용(공유) 링크에서도 롤체 화면이 그대로 뜨게.
        # 네트워크는 타지 않는다(수집은 api_load·api_refresh 가 미리 해 둔 캐시 파일만 읽는다).
        payload["tft"] = _tft_payload()
    except Exception:  # noqa: BLE001
        pass
    for key, fn in (("cards", lambda: _cards_payload(data.get("members"))), ("news", _news_payload)):
        try:
            payload[key] = _embed(fn())
        except Exception:  # noqa: BLE001
            pass          # 못 만들면 페이지가 예전처럼 fetch("api/...")로 받아온다
    try:
        payload["patch"] = _patch_cached_payload()
    except Exception:  # noqa: BLE001
        pass
    try:
        # e스포츠 일정도 함께 — 보기 전용(공유) 링크에서는 api/esports 에 닿지 못한다.
        # 기다리는 시간은 인자로 받은 예산 안에서만 (없으면 캐시 값만 싣는다).
        esp = _esports_compact(_esports_payload(full=False, wait=esp_wait))
        if esp:
            payload["esports"] = esp
    except Exception:  # noqa: BLE001
        pass
    try:
        # 실시간 레이더·5:5 스카우팅 보드도 함께 — 공유 링크에서는 api/live 에 닿지 못한다.
        # 조회 예산도 남은 시간 안에서만 — 다 쓰면 캐시 스냅샷만 싣는다.
        payload["live"] = _embed_live(_live_payload(force=False, budget=live_budget))
    except Exception:  # noqa: BLE001
        pass          # 못 실으면 페이지는 api/live 로 받아오고, 그것도 안 되면 레이더를 숨긴다
    # 60KB(LOAD_SOFT_LIMIT) 를 넘으면 경기 보드부터 덜어낸다 (total_games 는 그대로).
    # 그래도 넘치면 롤체 쪽 선택 재료(로비 상세 → 메타 통계 → 추천덱 → 1등 덱 → 피드) 순서로 줄인다.
    games = (payload.get("squad") or {}).get("games") or []
    tft = payload.get("tft") or {}

    def _over():
        return len(_json_bytes(payload)) > LOAD_SOFT_LIMIT - 900

    while games and _over() and len(games) > 2:
        games.pop()
    if tft.get("L"):
        # 로비 상세는 최신 한 판만 남기고 덜어낸다 — 보기 전용 링크에서도 그 판은 펼쳐 볼 수 있게
        for mid in list(tft["L"])[1:]:
            if not _over():
                break
            tft["L"].pop(mid, None)
    for step in ("L", "kx", "kd", "w", "m"):
        if not _over():
            break
        if step == "L" and tft.get("L"):
            tft["L"] = {}                     # 로비 상세는 api/tft/match 로 받아온다
        elif step == "kx" and (tft.get("k") or {}).get("x"):
            tft["k"]["x"] = tft["k"]["x"][:4]
        elif step == "kd" and (tft.get("k") or {}).get("d"):
            tft["k"]["d"] = tft["k"]["d"][:6]
        elif step == "w" and tft.get("w"):
            tft["w"] = tft["w"][:5]
        elif step == "m" and tft.get("m"):
            tft["m"] = tft["m"][:6]
    while games and _over():
        games.pop()
    if payload.get("squad"):
        payload["squad"]["shown_games"] = len(games)
    return payload


def _json_response(payload, status=200):
    return app.response_class(_json_bytes(payload), status=status, mimetype="application/json")


def _empty_data():
    """fow.lol 도 캐시도 못 쓸 때 — 500 대신 200으로 '못 불러왔다'는 화면을 내려준다."""
    return {"fetched_at": None, "members": {}, "order": [m["key"] for m in MEMBERS],
            "squad": {}, "errors": ["전적을 불러오지 못했어요"]}


def _needs_details(squad, det, age):
    """오늘 함께 뛴 경기의 상세가 캐시에 없거나(새로 올라온 판) 상세 형식이 바뀌었으면 True."""
    sq = squad or {}
    if sq.get("detail_gap") and age > 600:
        return True
    day = sq.get("day")
    for g in sq.get("games") or []:
        if g.get("day") and day and g.get("day") != day:
            continue            # 누적 보드의 지난 날짜 판은 이미 기록으로 남아 있으니 다시 받지 않는다
        if (det or {}).get(g.get("id"), {}).get("v") != DETAIL_VERSION:
            return True
    return False


def _safe_payload(data, budget=None, uid=None):
    """payload 를 못 만들어도(예상 못 한 값 등) 500 대신 빈 화면 안내를 200으로 내려준다."""
    try:
        return _load_payload(data, budget=budget, uid=uid)
    except Exception:  # noqa: BLE001
        pass
    try:
        return {"fetched_at": (data or {}).get("fetched_at"), "errors": ["전적을 불러오지 못했어요"],
                "order": [m["key"] for m in MEMBERS], "members": {}, "squad": {},
                "votes": {"counts": {}, "total": 0}, "my_vote": None, "tft": _tft_payload()}
    except Exception:  # noqa: BLE001
        return {"errors": ["전적을 불러오지 못했어요"], "members": {}}


def _spawn(fn):
    """fn() 을 뒤 스레드로 띄우고 (thread, box) 를 돌려준다 — box['v'] 에 결과, box['e'] 에 예외.
    서로 기다릴 필요 없는 두 일(협곡 fow.lol 갱신과 롤체 MetaTFT 갱신)을 나란히 돌릴 때 쓴다."""
    box = {}

    def run():
        try:
            box["v"] = fn()
        except Exception as e:  # noqa: BLE001
            box["e"] = e

    th = threading.Thread(target=run, daemon=True)
    th.start()
    return th, box


def _budgeted(fn, deadline):
    """fn() 을 다른 스레드에 띄우고 deadline 까지만 기다린다 — 늦으면 (None, True).

    바깥 HTTP 가 타임아웃을 어기고 늘어지는 경우에도 응답은 반드시 답해야 한다(백엔드 한도 10초).
    요청이 끝나면 프로세스째 사라지므로 늦은 스레드는 그냥 두고 기다리지 않는다. 그 스레드가
    나중에 파일에 써 두는 캐시는 다음 요청이 그대로 쓴다.
    """
    th, box = _spawn(fn)
    th.join(max(0.0, deadline - time.time()))
    if th.is_alive():
        return None, True
    if "e" in box:
        return None, False
    return box.get("v"), False


@app.get("/api/load")
def api_load():
    started = time.time()
    hard = started + LOAD_HARD          # 이 시각까지는 반드시 답한다 (요청 한도 10초)
    data = None
    rebuilt = False

    # 0) 앱을 열면 **협곡(fow.lol 갱신)과 롤체(MetaTFT refresh+lookup)를 동시에** 최신으로 만든다.
    #    버튼을 누르지 않아도 두 모드가 한 번에 새로와진다.
    #    롤체를 먼저 순서대로 기다리면 7.2초 예산에서 협곡이 뒤로 밀렸다 — 롤체는 스레드로 먼저 띄워
    #    협곡 재수집과 나란히 돌리고, 둘 다 끝난 뒤(예산 안에서) 한 번에 답한다.
    #    롤체는 30초(TFT_TTL) 안이면 캐시를 바로 돌려주므로 대개 즉시 끝난다.
    tft_deadline = min(started + TFT_LOAD_CAP, hard - 1.2)
    tft_th, _tft_box = _spawn(lambda: _tft_touch(tft_deadline))

    # 1) 앱을 여는 것만으로 최신: 마지막 갱신에서 30초가 지났으면 fow.lol 갱신(renew) + 전적 재수집을 스스로 돌린다.
    #    이 응답이 그대로 보기 전용(공유) 링크의 스냅샷이 되므로 앱 화면과 웹 링크가 한 번에 최신이 된다.
    #    30초 안(페이지가 initialData 직후 api/load 를 한 번 더 부르는 경우 등)에는 겹쳐 돌리지 않고 캐시를 준다.
    #    갱신은 남은 예산 안에서만 기다리고, 넘길 것 같으면 지금 있는 캐시로 답한다 — 새 판은 다음 요청이 이어받는다.
    if _claim_refresh(started):
        try:
            got, _late = _budgeted(lambda: _renew_and_build(hard - 2.0), hard - 1.8)
            if got:
                data, details, _renew = got
                _write_cache(data, details)
                _mark_refresh()
                rebuilt = True
        except Exception:  # noqa: BLE001   네트워크·파싱 오류로 500 이 되지 않게 캐시로 내려간다
            data = None
        finally:
            _release_refresh()

    # 롤체 갱신 스레드도 남은 예산 안에서 마저 기다린다 — 협곡·롤체 둘 다 최신이 된 뒤 한 판에 답한다
    tft_th.join(max(0.0, hard - 1.1 - time.time()))

    cache = _read_cache()
    if data is None:
        data = load_cache_data()
    if data is None:                     # 캐시도 없을 때만 그 자리에서 한 번 만들어 본다
        got, _late = _budgeted(
            lambda: build_data(None, detail_deadline=max(0.5, hard - time.time() - 1.6),
                               deadline=hard - 1.4), hard - 1.2)
        if got:
            data, details = got
            _write_cache(data, details)
            _mark_refresh()
            rebuilt = True
        else:
            data = _empty_data()

    age = time.time() - (cache.get("_ts") or 0)
    stale = data is None or age > CACHE_MAX_AGE
    if not stale:
        stale = _needs_details(data.get("squad"), cache.get("details"), age)
    if stale and not rebuilt:
        # 예전 규칙(15분 넘은 캐시·빠진 상세) — 이번에 자동 갱신을 못 돌렸거나 실패했을 때의 안전망
        got, _late = _budgeted(
            lambda: build_data(None, detail_deadline=max(0.8, hard - time.time() - 1.4),
                               deadline=hard - 1.2), hard - 1.0)
        if got:
            data, details = got
            _write_cache(data, details)
            _mark_refresh()
    # 메타덱(롤체지지) — 1시간 캐시. 묵었으면 남은 시간 안에서만 받고, 실패하면 지난 값을 그대로 쓴다
    if hard - time.time() > 1.3:
        _budgeted(lambda: _tft_meta_touch(min(hard - 0.9, time.time() + 1.5)),
                  min(hard - 0.9, time.time() + 1.5))
    uid = request.headers.get("X-User") or ""
    payload, _late = _budgeted(
        lambda: _load_payload(data, max(0.0, hard - time.time() - 0.2), uid), hard - 0.18)
    if payload is None:
        # 늦었을 때 — 전적 본문만(네트워크 없이 바로 나오는 몫) 담아 200 으로 답한다
        try:
            payload = _payload(data, uid)
        except Exception:  # noqa: BLE001
            payload = _safe_payload(data, 0.0, uid)
    return _json_response(payload)


@app.post("/api/refresh")
def api_refresh():
    import requests
    started = time.time()
    hard = started + LOAD_HARD          # 이 시각까지는 반드시 답한다 (요청 한도 10초)
    session = requests.Session()
    body = request.get_json(silent=True) or {}
    only = body.get("only") if isinstance(body.get("only"), list) else None

    # 0) 롤체(MetaTFT refresh+lookup)도 협곡(fow.lol) 갱신과 **동시에** — 두 모드를 한 번에 최신으로 만든다.
    #    20초 넘게 묵었을 때만 실제로 받아 온다(그 안이면 캐시). 늦어도 남은 예산 안에서만 기다린다.
    tft_deadline = min(started + TFT_LOAD_CAP, hard - 1.2)
    tft_th, _tft_box = _spawn(lambda: _tft_touch(tft_deadline, max_age=20))

    def work():
        # 1) fow.lol 에게 라이엇 서버의 새 전적을 먼저 긁어오게 한다 (페이지 읽기만으로는 안 온다).
        #    갱신이 실패하거나 시간이 모자라도 refresh 는 그대로 진행한다.
        renew = _renew_members(session, only=only,
                               budget=max(0.8, min(REFRESH_RENEW_BUDGET, hard - time.time() - 3.6)),
                               deadline=hard - 3.0)
        # 2) 갱신된 페이지를 읽어 캐시·누적 기록을 새로 만든다 (남은 예산 안에서만)
        data, details = build_data(session,
                                   detail_deadline=max(0.6, hard - time.time() - 1.5),
                                   deadline=hard - 1.3)
        _write_cache(data, details)
        _mark_refresh()               # 이 시각부터 30초 안에는 /api/load 가 갱신을 겹쳐 돌리지 않는다
        return data, renew

    # 갱신+재수집은 남은 예산 안에서만 — 늦어지면 이번 응답은 캐시로 담고(200), 끝난 스레드가 캐시를 새로 써 둔다
    got, _late = _budgeted(work, hard - 1.1)
    if got:
        data, renew = got
    else:
        data, renew = load_cache_data(), None
    if data is None:
        data = _empty_data()

    # 3) 롤체 갱신 스레드도 남은 예산 안에서 마저 기다린다 — 협곡·롤체 둘 다 최신이 된 뒤 한 번에 답한다
    tft_th.join(max(0.0, hard - 1.1 - time.time()))
    if hard - time.time() > 1.3:
        _budgeted(lambda: _tft_meta_touch(min(hard - 0.9, time.time() + 1.2)),
                  min(hard - 0.9, time.time() + 1.2))
    uid = request.headers.get("X-User") or ""
    payload, _late = _budgeted(
        lambda: _load_payload(data, max(0.0, hard - time.time() - 0.2), uid), hard - 0.18)
    if payload is None:
        # 늦었을 때 — 전적 본문만(네트워크 없이 바로 나오는 몫) 담아 200 으로 답한다
        try:
            payload = _payload(data, uid)
        except Exception:  # noqa: BLE001
            payload = _safe_payload(data, 0.0, uid)
    payload["renew"] = renew          # 갱신 결과(ok·skip·fail) — 화면에는 싣지 않는다
    return _json_response(payload)


@app.post("/api/tft/refresh")
def api_tft_refresh():
    """롤체 모드 전용 새로고침 — 롤체 데이터만 다시 받는다 (오늘의 신·서열표·1등 덱·최근 매치·메타덱)."""
    started = time.time()
    hard = started + LOAD_HARD
    _budgeted(lambda: _tft_touch(min(started + TFT_BUDGET, hard - 1.5), max_age=0),
              min(started + TFT_BUDGET, hard - 1.5))
    if hard - time.time() > 1.3:
        _budgeted(lambda: _tft_meta_touch(min(hard - 0.9, time.time() + TFT_META_BUDGET), max_age=0),
                  min(hard - 0.9, time.time() + TFT_META_BUDGET))
    tft, _late = _budgeted(_tft_payload, hard - 0.15)
    return _json_response({"ok": True, "tft": tft})


@app.get("/api/tft/match/<mid>")
def api_tft_match(mid):
    """한 판의 로비 8명 상세 — 롤체 매치 카드를 펼쳤을 때 부른다.
    수집해 둔 tft_matches.json 에서 꺼내고, 모르는 닉네임은 이 요청 안에서 몇 개만 받아 온다."""
    mid = re.sub(r"[^0-9]", "", str(mid or ""))
    lob = (_tft_lobbies_read() or {}).get(mid)
    if not lob:
        return _json_response({"ok": False, "error": "no detail", "id": mid})
    try:
        cache = _tft_read() or {}
        mem = cache.get("members") or {}
        mp = _tft_member_puuids(mem)
        pps = [r[1] for r in (lob.get("p") or [])]
        names = _tft_resolve_names(pps, budget=3.4)
        return _json_response({"ok": True, "m": _tft_lobby_out(mid, lob, names, mp, _tft_tiers(mem))})
    except Exception:  # noqa: BLE001
        return _json_response({"ok": False, "error": "failed", "id": mid})


@app.post("/api/vote")
def api_vote():
    body = request.get_json(silent=True) or {}
    target = body.get("target")
    if target not in MEMBER_KEYS:
        return jsonify(ok=False, error="unknown target"), 400
    uid = request.headers.get("X-User") or ""
    if not uid:
        return jsonify(ok=False, error="no user"), 400
    with LOCK:
        votes = _votes()
        votes[uid] = target
        tmp = VOTE_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(votes, f, ensure_ascii=False)
        os.replace(tmp, VOTE_PATH)
    return jsonify(ok=True, my_vote=target, **_tally())


def _refresh_comments(games):
    """읽어 둔 누적 기록(gid→경기)의 한줄평을 현재 문구 버전으로 다시 계산한다 (그 판 수치만 사용).
    파일은 건드리지 않고 그 dict 를 고친다 — 저장은 부른 쪽(_squad·_upgrade_comments)이 한 번에 한다."""
    changed = 0
    for gid, g in (games or {}).items():
        if g.get("cv") == COMMENT_VERSION or not g.get("allies"):
            continue
        try:
            c, k = _one_liner(gid, bool(g.get("win")), g.get("mins"),
                              g.get("allies") or [], g.get("enemies") or [])
        except Exception:  # noqa: BLE001
            continue
        if c:
            g["comment"], g["ckind"], g["cv"] = c, k, COMMENT_VERSION
            changed += 1
    return changed


def _upgrade_comments():
    """저장된 누적 기록의 한줄평을 현재 문구 버전으로 다시 계산해 파일에 쓴다."""
    games, tries = _read_history()
    if not games:
        return 0
    changed = _refresh_comments(games)
    if changed:
        _write_history(games, tries)
    return changed


# ======================================================================
#  실시간 레이더 · 능력치 카드 · AI 뉴스  (api/load 64KB 한도 밖의 별도 엔드포인트)
# ----------------------------------------------------------------------
#  · GET api/live  : fow.lol /api/livegame?sid=&region=kr 로 6명의 인게임 여부 (10초 캐시,
#                    ?force=1 은 무시하고 즉시 조회) + 게임 중이면 양 팀 5:5 스카우팅 보드(match)
#  · GET api/cards : DATA_DIR/squad_history.json 의 실제 누적 전적만으로 OVR·5스탯 산출
#  · GET api/news  : 오늘 날짜 + 누적 39판 실제 수치로 만든 스포츠 뉴스 대본 + 오디오 정보
# ======================================================================
LIVE_PATH = os.path.join(DATA_DIR, "live_cache.json")
NEWS_PATH = os.path.join(DATA_DIR, "news_cache.json")
NEWS_META = os.path.join(os.path.dirname(os.path.abspath(__file__)), "news_meta.json")
# 폴더에는 .json 을 올릴 수 없으므로 오디오 정보는 코드에 둔다 (news.mp3 은 페이지 폴더에 있다)
NEWS_AUDIO = {"file": "news.mp3", "date": "2026-12-11", "duration": 94.5,
              "voice": "ko-KR-InJoonNeural", "bytes": 283988}
LIVE_TTL = 10          # 초 — 로딩창에 들어가자마자 잡히도록 짧게. ?force=1 은 이 캐시를 건너뛴다
LIVE_TIMEOUT = 4.0     # 한 명 조회에 쓸 시간(초). 요청 한도는 10초
CARD_STAT_KEYS = ("atk", "def", "dmg", "vis", "win")
COMMENT_VERSION = 5    # 한줄평 문구 버전 — 올리면 저장된 누적 기록의 한줄평을 다시 쓴다
#  4: 특정 멤버 이름을 빼고 그 판의 팀 수치(킬·골드·시간)와 챔피언 기준으로 다시 쓴 문구
#  5: 골드 분기 문구를 한 줄에 들어가게 다듬음(4로 저장된 판도 다시 쓴다)


def _now_label():
    return datetime.now(KST).strftime("%H:%M:%S")


def _sids():
    """멤버별 fow sid — squad_cache.json 에 이미 있는 값을 그대로 쓴다."""
    cache = _read_cache()
    out = {}
    for key, md in (cache.get("members") or {}).items():
        if md.get("sid"):
            out[key] = str(md["sid"])
    return out


# fow.lol 라이브게임 머리말의 큐 이름(한·영문) → 우리말
LIVE_QUEUES = (
    (("mayhem",), "칼바람 메이헴"),
    (("aram", "칼바람"), "칼바람"),
    (("개인/2인",), "솔로랭크"),
    (("자유 5대5", "자유랭크"), "자유랭크"),
    (("아레나",), "아레나"),
    (("일반 게임", "일반게임"), "일반"),
    (("ranked flex", "flex"), "자유랭크"),
    (("ranked solo", "solo/duo", "solo duo", "solo"), "솔로랭크"),
    (("arena",), "아레나"),
    (("urf",), "URF"),
    (("one for all",), "단일 챔피언"),
    (("nexus blitz",), "돌격 넥서스"),
    (("clash",), "격전"),
    (("swift",), "신속 대전"),
    (("normal", "blind", "draft"), "일반"),
    (("custom",), "사용자 설정"),
    (("tutorial",), "튜토리얼"),
)


def _live_queue_name(raw):
    low = (raw or "").lower()
    if not low:
        return "게임 중"
    for keys, ko in LIVE_QUEUES:
        if any(k in low for k in keys):
            return ko
    return _text(raw)


def _live_seconds(text):
    """'13 minutes 25 seconds' / '13분 25초' → 초."""
    t = text or ""
    m = re.search(r"(\d+)\s*(?:minutes?|분)", t)
    s = re.search(r"(\d+)\s*(?:seconds?|초)", t)
    if m:
        return int(m.group(1)) * 60 + (int(s.group(1)) if s else 0)
    m = re.search(r"(\d+):(\d{2})", t)
    if m:
        return int(m.group(1)) * 60 + int(m.group(2))
    return None


# ---- 인게임 10인 스카우팅 ----
# fow.lol /api/livegame 의 게임 중 응답에는 양 팀 5명씩 들어 있다:
#   <div class="livegame_vs">
#     <div class="livegame_team">   ← 왼쪽 = 블루 진영, 5명의 livegame_player left_side
#     <div class="livegame_middle">
#     <div class="livegame_team">   ← 오른쪽 = 레드 진영, 5명의 livegame_player right_side
#   선수 한 명: tier_rank_box(솔랭·자랭) + perk(룬) + summoner_link(이름#태그) + spell/{id}.png 2개 + champ/{id}_64.png
#   소환사명을 공개하지 않은 선수는 이름 자리에 챔피언 영문명만 온다(태그 없음) — 익명으로 표시한다.
# 포지션 라벨은 아래 LANE_BY_SLOT(진영 슬롯 순서)으로 달고, 스펠은 칸을 그대로 2개 보여준다.
SPELL_LANE = ((11, "정글"), (12, "탑·미드"), (3, "서폿"), (7, "원딜"),
              (21, "원딜"), (1, "원딜"), (14, "탑·미드"), (6, "탑·미드"))
# fow의 인게임 진영 5칸은 실제 라인 순서다 (KR 50팀 실측: 강타가 48팀에서 2번째 칸,
# 1번째 탑 챔프·4번째 원딜·5번째 서폿과 챔프 구성이 일치) — 포지션 칩은 이 순서로 단다.
LANE_BY_SLOT = ("탑", "정글", "미드", "원딜", "서폿")


def _lane_hint(ids):
    """스펠만으로 본 포지션 단서(참고값). 강타→정글, 순간이동→탑·미드, 탈진→서폿,
    회복·방어막·정화→원딜, 점화·유체화→탑·미드. 확신할 수 없는 조합은 빈 문자열.
    화면의 포지션 칩은 이 값 대신 실제 슬롯 순서(LANE_BY_SLOT)를 쓴다 — 이쪽이 정확하다."""
    ids = set(ids or [])
    for sid, lane in SPELL_LANE:
        if sid in ids:
            return lane
    return ""


def _tier_boxes(part):
    """<DIV class='tier_rank_box tier_diamond'>D2</DIV> → [{'tier': 'DIAMOND', 'code': 'D2'}, …]
    fow는 첫 칸에 솔랭, 둘째 칸에 자랭을 그린다(자랭은 있는 선수만)."""
    out = []
    for m in re.finditer(r"tier_rank_box tier_(\w+)'\s*>([^<]*)<", part):
        code = _text(m.group(2))
        if m.group(1).lower() == "unranked" or not code:
            continue
        out.append({"tier": m.group(1).upper(), "code": code})
    return out


def _live_players(h):
    """livegame HTML → (블루 5명, 레드 5명). 왼쪽 진영이 블루다."""
    blue, red = [], []
    for blk in h.split('<div class="livegame_player')[1:]:
        blk = blk.lstrip()
        if blk.startswith("left_side"):
            box = blue
        elif blk.startswith("right_side"):
            box = red
        else:
            continue
        body = blk.split("livegame_ban")[0]      # 아래 금지 챔피언 줄은 이 선수의 것이 아니다
        tr = re.search(r'<div class="livegame_tierrank">(.*?)'
                       r'(?=<div class="livegame_perk"|<div class="livegame_name")', body, re.S)
        tiers = _tier_boxes(tr.group(1)) if tr else []
        p = {"solo": tiers[0] if tiers else None, "flex": tiers[1] if len(tiers) > 1 else None}
        nm = re.search(r'summoner_link"[^>]*href="([^"]+)"[^>]*>(.*?)<SPAN class=.tag.>#([^<]+)</SPAN>',
                       body, re.S)
        if nm:
            p["name"], p["tag"], p["hidden"] = _text(nm.group(2)), _text(nm.group(3)), False
        else:
            hm = re.search(r'<div class="livegame_name">([^<]+)<', body)
            p["name"], p["tag"], p["hidden"] = (_text(hm.group(1)) if hm else None), None, True
        cm = re.search(r"champ/(\d+)_64\.png'[^>]*alt='([^']*)'", body)
        if cm:
            p["cid"], p["champ"] = int(cm.group(1)), _text(cm.group(2))
        spells = [(int(i), _text(n)) for i, n in
                  re.findall(r"/spell/(\d+)\.png'[^>]*alt='([^']*)'", body)][:2]
        p["spells"] = [{"id": i, "name": n} for i, n in spells]
        p["spell_hint"] = _lane_hint([i for i, _ in spells])
        ci = body.find("livegame_champinfo")          # 그 챔피언으로 뛴 판 수·승률·KDA
        seg = body[ci:ci + 260] if ci >= 0 else ""
        cg = re.search(r"<div>(\d+) 게임</div>", seg)
        cwr = re.search(r"winrate_\w'[^>]*>([\d.]+)%", seg)
        ck = re.search(r"kda_\w'[^>]*>([\d.]+)<", seg)
        p["cg"] = int(cg.group(1)) if cg else None
        p["cwr"] = _num(cwr.group(1)) if cwr else None
        p["ckda"] = _num(ck.group(1)) if ck else None
        mk = MEMBER_BY_FULL.get(("%s#%s" % (p["name"], p["tag"])).lower()) if p.get("tag") else None
        p["squad"] = mk
        p["real"] = MEMBER_REAL.get(mk) if mk else None
        p["opgg"] = ("https://www.op.gg/summoners/kr/" +
                     urllib.parse.quote((p["name"] or "") + "-" + (p["tag"] or ""))) if p.get("tag") else None
        box.append(p)
    for group in (blue, red):
        for p in group:
            p["is_squad"] = bool(p.get("squad"))
            p["key"] = p.get("squad")
    return blue, red


def _parse_live_board(h):
    """게임 중 응답 → 양 팀 5:5 스카우팅 보드. 우리 방 멤버가 있는 진영이 our_team.
    보드가 없으면(게임 중 아님·조회 실패) None."""
    blue, red = _live_players(h)
    if len(blue) + len(red) < 2:
        return None
    squads = {"blue": sum(1 for p in blue if p.get("squad")),
              "red": sum(1 for p in red if p.get("squad"))}
    if squads["blue"] or squads["red"]:
        our = "blue" if squads["blue"] >= squads["red"] else "red"
    else:
        our = "blue"          # 누가 우리 편인지 못 찾았을 때의 기본값 (our_known=False 로 알린다)
    head = re.search(r'<div class="livegame_header">\s*<div>(.*?)</div>', h, re.S)
    raw = _text(head.group(1)) if head else ""
    parts = [x.strip() for x in re.split(r"[⁝|]", raw) if x.strip()]
    secs = _live_seconds(parts[-1]) if parts else None
    gid = re.search(r"/api/spectate\?gid=(\d+)", h)
    mp = parts[1] if len(parts) >= 3 else None
    # 슬롯 순서 = 라인 순서는 소환사의 협곡에서만 성립한다 (칼바람·아레나는 라인이 없다)
    lane_mode = bool(mp) and "협곡" in mp
    for group in (blue, red):
        for i, p in enumerate(group):
            p["pos"] = LANE_BY_SLOT[i] if lane_mode and len(group) == 5 and i < len(LANE_BY_SLOT) else ""
            p["hint"] = p["pos"]        # 칼바람처럼 라인이 없는 모드에서는 포지션 칩을 달지 않는다
    return {"queue": _live_queue_name(parts[0]) if parts else "게임 중",
            "queue_raw": parts[0] if parts else None,
            "map": mp,
            "seconds": secs, "mins": round(secs / 60.0, 1) if secs else None,
            "our_team": our, "our_known": bool(squads["blue"] or squads["red"]),
            "blue": blue, "red": red, "players": len(blue) + len(red),
            "gid": gid.group(1) if gid else None}


def _parse_live_page(page, member):
    """fow.lol /api/livegame 응답 → 'live' | 'idle' | 'error' + 상세.
    (인자 이름을 html 로 두면 아래 html.unescape() 가 문자열에 가려진다 — page 로 받는다.)

    실제 응답 두 모양을 확인해 두었다:
      · 게임 중   : <div class="livegame_container"> … livegame_header 안에 '큐 ⁝ 맵 ⁝ 13 minutes 25 seconds'
                    양 팀 5명씩 livegame_player 블록(이름#태그 + 스펠 2개 + champ/{id}_64.png + 티어 칸)
      · 게임 중 아님: <div class="livegame_msgbox"> '… is not in an active game.'
      · 조회 실패  : livegame_msgbox 안 'Riot API ERROR.'
    """
    h = page or ""
    if "livegame_container" not in h:
        if "Riot API ERROR" in h:
            return {"state": "error"}
        return {"state": "idle"}
    head = re.search(r'<div class="livegame_header">\s*<div>(.*?)</div>', h, re.S)
    raw = _text(head.group(1)) if head else ""
    parts = [p.strip() for p in re.split(r"[⁝|]", raw) if p.strip()]
    queue_raw = parts[0] if parts else ""
    clock = parts[-1] if len(parts) > 1 else (parts[0] if parts else "")
    secs = _live_seconds(clock)
    champ = cid = None
    for block in re.split(r'<div class="livegame_player', h)[1:]:
        nm = re.search(r"summoner_link\"[^>]*>([^<]+)<SPAN class='tag'>#([^<]+)</SPAN>", block)
        if not nm:
            continue
        if (html.unescape(nm.group(1)).strip().lower() != (member["name"] or "").lower()
                or nm.group(2).strip().lower() != (member["tag"] or "").lower()):
            continue
        cm = re.search(r"champ/(\d+)_64\.png[^>]*alt='([^']*)'", block)
        if cm:
            cid, champ = int(cm.group(1)), html.unescape(cm.group(2))
        break
    return {"state": "live", "queue": _live_queue_name(queue_raw), "queue_raw": _text(queue_raw),
            "seconds": secs, "mins": round(secs / 60.0, 1) if secs else None,
            "champ": champ, "cid": cid, "players": h.count('class="livegame_player') or None,
            "match": _parse_live_board(h)}


def _check_live_one(sid, member, timeout=LIVE_TIMEOUT):
    import requests
    try:
        r = requests.get(BASE + f"/api/livegame?sid={sid}&region=kr",
                         timeout=timeout, headers=HEADERS)
        if r.status_code != 200:
            return {"state": "error"}
        return _parse_live_page(r.text, member)
    except Exception:  # noqa: BLE001
        return {"state": "error"}


def _live_payload(force=False, budget=None):
    cached = None
    try:
        with open(LIVE_PATH, encoding="utf-8") as f:
            cached = json.load(f)
    except Exception:  # noqa: BLE001
        cached = None
    if (not force and cached and cached.get("data")
            and time.time() - (cached.get("_ts") or 0) < LIVE_TTL):
        return cached["data"]
    # 예산이 없으면 네트워크를 안 타고 가진 값으로 바로 답한다 (요청 한도 10초 보호)
    if budget is not None and budget <= 0.25:
        if cached and cached.get("data"):
            return cached["data"]
        return {"live": [], "active_count": 0, "unknown": [], "match": None,
                "checked_at": _now_label(), "checked_epoch": int(time.time()),
                "members": 0, "ttl": LIVE_TTL}

    sids = _sids()
    by_key = {m["key"]: m for m in MEMBERS}
    results = {}
    keys = [m["key"] for m in MEMBERS if m["key"] in sids]
    if keys:
        wait = budget if budget is not None else 7.5
        per = max(0.8, min(LIVE_TIMEOUT, wait))
        pool = ThreadPoolExecutor(max_workers=6)
        try:
            futs = {pool.submit(_check_live_one, sids[k], by_key[k], per): k for k in keys}
            try:
                for fut in as_completed(futs, timeout=max(0.2, wait)):
                    try:
                        results[futs[fut]] = fut.result()
                    except Exception:  # noqa: BLE001
                        continue
            except FuturesTimeoutError:
                pass
        finally:
            pool.shutdown(wait=False, cancel_futures=True)   # 늦은 조회는 기다리지 않는다

    live, unknown, board, board_n = [], [], None, -1
    for m in MEMBERS:
        k = m["key"]
        res = results.get(k) or {"state": "error" if k in sids else "unknown"}
        st = res.get("state")
        if st == "live":
            live.append({"key": k, "real": m["real"], "name": m["name"], "tag": m["tag"],
                         "queue": res.get("queue"), "queue_raw": res.get("queue_raw"),
                         "champ": res.get("champ"), "cid": res.get("cid"),
                         "mins": res.get("mins"), "seconds": res.get("seconds"),
                         "players": res.get("players")})
            bd = res.get("match")
            if bd:                       # 같은 판에 여러 명이 있으면 우리 방이 가장 많이 든 보드를 쓴다
                n = sum(1 for p in bd["blue"] + bd["red"] if p.get("squad"))
                if n > board_n:
                    board, board_n = bd, n
        elif st != "idle":
            unknown.append(m["real"])

    data = {"live": live, "active_count": len(live), "unknown": unknown,
            "match": board,
            "checked_at": _now_label(),
            "checked_epoch": int(time.time()),
            "members": len(keys), "ttl": LIVE_TTL}
    try:
        tmp = LIVE_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"_ts": time.time(), "data": data}, f, ensure_ascii=False)
        os.replace(tmp, LIVE_PATH)
    except Exception:  # noqa: BLE001
        pass
    return data


@app.get("/api/live")
def api_live():
    force = (request.args.get("force") or "") in ("1", "true", "yes")
    return jsonify(_live_payload(force=force))


# ---------------------------------------------------------------- 능력치 카드
def _clamp(v, lo, hi):
    return max(lo, min(hi, v))


# ---- 스탯 만점 기준 (2026-12-11 상향) ----
# 예전에는 KDA 7·킬관여 80%·분당 딜 1100·시야 85 가 만점이라 평범한 성적도 50~80점이 나왔다.
# 지금은 '만점 = 그 자리에서 거의 최고'가 되도록 기준을 올려, 같은 성적이 예전보다 5~10점 낮게 나온다.
KDA_FULL = 7.5          # KDA 7.5 → ATK 교전 몫 만점 (예전 7)
KP_FULL = 88.0          # 킬관여 88% → 만점 (예전 80)
DEATH_OFF = 1.8         # 판당 데스 1.8 이하면 DEF 만점 (예전 2)
DEATH_RANGE = 7.2       # 그 위로 7.2 판을 더 죽으면 0점 — 판당 9데스 (예전 2+8=10)
DPM_FULL = 1200.0       # 분당 딜 1200 → 화력 만점 (예전 1100)
CS_FULL = 9.0           # 분당 CS 9 → 시야 몫 만점 (예전 8)
VIS_FULL = 90.0         # 평균 시야 90 → 만점 (예전 85)
SUP_KP_FULL = 82.0      # 서포터 판 화력: 킬관여 82% (예전 72)
SUP_DPM_FULL = 620.0    # 서포터 판 화력: 분당 딜 620 (예전 550)
SUP_VIS_FULL = 100.0    # 서포터 판 시야: 100 이 만점 — CS 항목이 없어 시야 하나로만 본다 (예전 75)
MVP_FULL = 0.45         # 경기 MVP 비율 45% → 만점 (예전 40%)
SUP_DETECT_CS = 3.0     # 개인 카드에서 CS/분 3 미만 + 시야 40↑ 이면 서포터로 본다
SUP_DETECT_VIS = 40.0

# 서포터 판 판별에 쓰는 서폿 아이템(월드 아틀라스·도란의 재생석 계열 등)
SUPPORT_ITEMS = (3865, 3866, 3867, 3869, 3870, 3871, 3876, 3877)
SUPPORT_ITEM_SET = set(SUPPORT_ITEMS)


def _is_support_game(r):
    """서포터 판 판별 — 서폿 아이템을 샀거나, CS/분 2.2 미만이면서 시야 25 이상."""
    ids = set()
    for it in (r.get("items") or []):
        try:
            ids.add(int(it))
        except (TypeError, ValueError):
            pass
    if ids & SUPPORT_ITEM_SET:
        return True
    return (r.get("csmin") or 0) < 2.2 and (r.get("vision") or 0) >= 25


def _dmg_vis(a, support=False):
    """한 집계(전체 또는 서포터 판/라인 판)에서 화력(DMG)·시야(VIS) 원점수.
    서포터 판은 CS·딜량으로 깎지 않는다 — 시야 하나로 VIS 를, 킬관여와 분당 딜로 DMG 를 매긴다."""
    n = max(1, a["n"])
    csmin = a["csmin"] / n
    vision = a["vision"] / n
    kp = a["kp"] / n
    dpm = a["dpm"]          # 이미 '총 딜량 ÷ 총 경기시간'의 분당 값이다
    if support:
        dmg = 99 * (0.55 * min(1.0, kp / SUP_KP_FULL) + 0.45 * min(1.0, dpm / SUP_DPM_FULL))
        vis = 99 * min(1.0, vision / SUP_VIS_FULL)
    else:
        dmg = 99 * min(1.0, dpm / DPM_FULL)
        vis = 99 * (0.5 * min(1.0, csmin / CS_FULL) + 0.5 * min(1.0, vision / VIS_FULL))
    return dmg, vis


def _card_stats(a, sup_agg=None):
    """누적 전적 집계 a → 5스탯(0~99). 모두 실제 수치에서 계산하고, 값이 0인 항목은 없다.
    사용한 산식(화면에도 같은 문구를 보여준다):
      ATK = 99 × (0.6·min(1, KDA/7.5) + 0.4·min(1, 킬관여/88))
      DEF = 99 × (1 − (판당 데스−1.8)/7.2)   (0.06~1로 자름)
      DMG = 99 × min(1, 분당 딜량/1200)
      VIS = 99 × (0.5·min(1, 분당 CS/9) + 0.5·min(1, 평균 시야/90))
      WIN = 99 × (0.65·승률 + 0.35·min(1, 경기 MVP 비율/0.45))
    sup_agg 는 서포터 판만 따로 집계한 값이다. 서포터 판이 섞여 있으면 DMG·VIS 만
    서포터 판 산식으로 다시 계산해 판 수 비율로 가중 평균한다(서포터가 손해 보지 않게).
    """
    n = max(1, a["n"])
    kda = (a["k"] + a["a"]) / max(1, a["d"])
    deaths = a["d"] / n
    kp = a["kp"] / n
    csmin = a["csmin"] / n
    vision = a["vision"] / n
    winrate = a["win"] / n
    mvp_rate = a["mvp"] / n
    atk = 99 * (0.6 * min(1.0, kda / KDA_FULL) + 0.4 * min(1.0, kp / KP_FULL))
    dfn = 99 * _clamp(1 - (deaths - DEATH_OFF) / DEATH_RANGE, 0.06, 1.0)

    n_sup = (sup_agg or {}).get("n") or 0
    if n_sup and n_sup < n:
        lane = {k: (a.get(k) or 0) - (sup_agg.get(k) or 0)
                for k in ("n", "dmg", "mins", "csmin", "vision", "kp")}
        lane["dpm"] = lane["dmg"] / max(1.0, lane["mins"])
        lane_dmg, lane_vis = _dmg_vis(lane)
        sup_dmg, sup_vis = _dmg_vis(sup_agg, support=True)
        w = n_sup / float(n)
        dmg = (1 - w) * lane_dmg + w * sup_dmg
        vis = (1 - w) * lane_vis + w * sup_vis
    elif n_sup:
        dmg, vis = _dmg_vis(a, support=True)      # 전부 서포터 판
    else:
        dmg, vis = _dmg_vis(a)
    win = 99 * (0.65 * winrate + 0.35 * min(1.0, mvp_rate / MVP_FULL))
    stats = {"atk": int(round(atk)), "def": int(round(dfn)), "dmg": int(round(dmg)),
             "vis": int(round(vis)), "win": int(round(win))}
    ovr = int(round(0.25 * stats["atk"] + 0.18 * stats["def"] + 0.22 * stats["dmg"]
                    + 0.17 * stats["vis"] + 0.18 * stats["win"]))
    return stats, ovr, {"kda": round(kda, 2), "deaths": round(deaths, 2), "kp": round(kp, 1),
                        "csmin": round(csmin, 1), "vision": round(vision, 1),
                        "dpm": int(round(a["dpm"])), "dmg": int(round(a["dmg"] / n)),
                        "winrate": round(100 * winrate, 1), "mvp": a["mvp"], "mvp_rate": round(mvp_rate, 3),
                        "sup": n_sup}


def _card_line(stats, r, personal=False):
    """가장 강한 스탯과 가장 약한 스탯을 실제 수치와 함께 한 줄로.
    personal=True 는 본인 최근 판 카드 — 딜량 대신 분당 골드(성장)를 쓴다."""
    epithet = {"atk": "교전 주도형", "def": "생존 우선형", "dmg": "딜 폭격형",
               "vis": "시야 장악형", "win": "승부사형"}
    good = {"atk": "KDA %.2f·킬관여 %.0f%%" % (r["kda"], r["kp"]),
            "def": "판당 데스 %.2f" % r["deaths"],
            "dmg": "분당 딜 %s" % format(r.get("dpm") or 0, ","),
            "vis": "시야 %.1f·CS %.1f" % (r["vision"], r["csmin"]),
            "win": "승률 %.1f%%·MVP %d회" % (r["winrate"], r.get("mvp") or 0)}
    bad = {"atk": "교전 지표(KDA %.2f)" % r["kda"],
           "def": "판당 데스(%.2f)" % r["deaths"],
           "dmg": "분당 딜(%s)" % format(r.get("dpm") or 0, ","),
           "vis": "시야(%.1f)" % r["vision"],
           "win": "승률(%.1f%%)" % r["winrate"]}
    if personal:
        gpm = format(r.get("gpm") or 0, ",")
        epithet["dmg"] = "성장 주도형"
        good["dmg"] = "분당 골드 %s" % gpm
        bad["dmg"] = "분당 골드(%s)" % gpm
        good["win"] = "승률 %.1f%%" % r["winrate"]
    ordered = sorted(CARD_STAT_KEYS, key=lambda k: -stats[k])
    top, low = ordered[0], ordered[-1]
    return "%s · 강점 %s / 약점 %s" % (epithet[top], good[top], bad[low])


# 능력치 카드 등급 — 2026-12-11 상향. 산식 기준을 올린 만큼 컷도 함께 올렸다.
# 실제 9개 카드 분포(37~55)에서 1위만 A, 중간이 B~C, 꼴찌가 D에 놓이고
# S는 다섯 축이 고르게 62 이상이어야 나온다 (지금은 아무도 없다).
TIER_RULES = (("S", 62), ("A", 54), ("B", 48), ("C", 42), ("D", 36), ("F", 0))
TIER_RULE_TEXT = "S 62↑ · A 54~61 · B 48~53 · C 42~47 · D 36~41 · F 35↓"


def _tier(ovr):
    """OVR → 등급 문자. 화면·문구가 같은 기준을 쓰도록 한 곳에서만 정한다."""
    for name, low in TIER_RULES:
        if ovr >= low:
            return name
    return "F"


# 함께한 판이 아직 없는 멤버(새로 들어온 계정)의 카드 — 본인 fow.lol 최근 전적만으로 계산한다.
# 개인 전적에는 판당 딜량이 없어 화력 대신 분당 골드(성장)를 쓰고, 같은 판 멤버가 없어 MVP 비율도 빠진다.
PERSONAL_MIN = 5        # 최근 판이 이보다 적으면 카드를 만들지 않는다 (한두 판으로 등급을 매기면 오해만 커진다)
PERSONAL_GPM = 480.0    # 성장(분당 골드) 만점 기준 (예전 450)
SUP_GPM = 420.0         # 서포터 판 성장 만점 — 서폿은 골드 수입이 구조적으로 낮다


def _personal_agg(games):
    """멤버 본인 최근 판(parse_games 결과)만으로 5스탯 재료를 모은다."""
    played = [g for g in (games or []) if g.get("k") is not None and not g.get("draw")]
    if len(played) < PERSONAL_MIN:
        return None
    a = {"n": len(played), "win": 0, "k": 0, "d": 0, "a": 0, "kp": 0.0, "csmin": 0.0,
         "vision": 0.0, "nvis": 0, "gpm": 0.0, "ngpm": 0, "last": None}
    for g in played:
        a["win"] += 1 if g.get("win") else 0
        a["k"] += g.get("k") or 0
        a["d"] += g.get("d") or 0
        a["a"] += g.get("a") or 0
        a["kp"] += g.get("kp") or 0
        a["csmin"] += g.get("csmin") or 0
        if g.get("vision") is not None:
            a["vision"] += g["vision"]
            a["nvis"] += 1
        if g.get("gold") and g.get("mins"):
            a["gpm"] += g["gold"] / g["mins"]
            a["ngpm"] += 1
        if g.get("ts") and (a["last"] or "") < g["ts"]:
            a["last"] = g["ts"]
    return a


def _personal_card(m, md):
    """멤버 한 명의 '본인 최근 N판' 카드. 판이 모자라면 None."""
    a = _personal_agg((md or {}).get("games"))
    if not a or not a["ngpm"]:
        return None     # 분당 골드(골드·판 길이)를 못 받은 예전 캐시라면 카드를 만들지 않는다
    n = a["n"]
    kda = (a["k"] + a["a"]) / max(1, a["d"])
    deaths = a["d"] / n
    kp = a["kp"] / n
    csmin = a["csmin"] / n
    vision = a["vision"] / a["nvis"] if a["nvis"] else 0.0
    gpm = a["gpm"] / a["ngpm"] if a["ngpm"] else 0.0
    winrate = a["win"] / n
    atk = 99 * (0.6 * min(1.0, kda / KDA_FULL) + 0.4 * min(1.0, kp / KP_FULL))
    dfn = 99 * _clamp(1 - (deaths - DEATH_OFF) / DEATH_RANGE, 0.06, 1.0)
    # CS 가 거의 없고 시야가 높은 최근 판 = 서포터. 서폿은 낮은 CS·골드로 깎지 않고
    # 시야와 서폿 기준 골드로 매긴다 (누적 카드의 서포터 판 보정과 같은 취지).
    sup_role = csmin < SUP_DETECT_CS and vision >= SUP_DETECT_VIS
    grow = 99 * min(1.0, gpm / (SUP_GPM if sup_role else PERSONAL_GPM))
    if sup_role:
        vis = 99 * min(1.0, vision / SUP_VIS_FULL)
    else:
        vis = 99 * (0.5 * min(1.0, csmin / CS_FULL) + 0.5 * min(1.0, vision / VIS_FULL))
    win = 99 * winrate
    stats = {"atk": int(round(atk)), "def": int(round(dfn)), "dmg": int(round(grow)),
             "vis": int(round(vis)), "win": int(round(win))}
    ovr = int(round(0.25 * stats["atk"] + 0.18 * stats["def"] + 0.22 * stats["dmg"]
                    + 0.17 * stats["vis"] + 0.18 * stats["win"]))
    raw = {"kda": round(kda, 2), "deaths": round(deaths, 2), "kp": round(kp, 1),
           "csmin": round(csmin, 1), "vision": round(vision, 1),
           "gpm": int(round(gpm)), "winrate": round(100 * winrate, 1), "mvp": 0, "games": n,
           "sup": bool(sup_role)}
    champ = sorted([c for c in (md or {}).get("champs") or [] if c.get("games")],
                   key=lambda c: -c["games"])
    champ = [{"cid": c.get("cid"), "name": c.get("champ"), "n": c["games"]} for c in champ]
    return {"key": m["key"], "real": m["real"], "name": m["name"], "tag": m["tag"],
            "opgg": "https://www.op.gg/summoners/kr/" + urllib.parse.quote(m["name"] + "-" + m["tag"]),
            "games": n, "ovr": ovr, "stats": stats, "raw": raw,
            "champ": champ[0] if champ else None,
            "champ2": champ[1] if len(champ) > 1 else None,
            "line": _card_line(stats, raw, personal=True),
            "basis": "personal", "last": (a["last"] or "")[:10]}


def _cards_payload(members=None):
    """능력치 카드 — 기본은 squad_history.json 의 '같은 팀 2명 이상 함께 뛴 판'.
    그런 판이 하나도 없는 멤버(새로 들어온 계정)는 본인 최근 전적만으로 카드를 만든다.
    members: 최신 캐시의 멤버 전적(parse_games 결과). 없으면 캐시 파일에서 읽는다."""
    if members is None:
        members = _read_cache().get("members") or {}
    games = list((_read_history()[0] or {}).values())
    games = [g for g in games if g.get("allies")]
    agg = {m["key"]: {"n": 0, "win": 0, "k": 0, "d": 0, "a": 0, "dmg": 0, "mins": 0,
                      "csmin": 0.0, "vision": 0.0, "kp": 0.0, "mvp": 0} for m in MEMBERS}
    # 서포터 판만 따로 집계 — 서폿 보정(화력·시야 산식)에 쓰려고 판 수·합계를 같이 센다
    sup = {m["key"]: {"n": 0, "dmg": 0, "mins": 0, "csmin": 0.0, "vision": 0.0, "kp": 0.0}
           for m in MEMBERS}
    champs = {m["key"]: {} for m in MEMBERS}
    per_game_mvp = []
    for g in games:
        rows = [r for r in g["allies"] if r.get("who") in agg]
        if not rows:
            continue
        rows.sort(key=lambda r: -(r.get("rate") or 0))
        per_game_mvp.append(rows[0]["who"])
        for r in rows:
            a = agg[r["who"]]
            a["n"] += 1
            a["win"] += 1 if g.get("win") else 0
            a["k"] += r.get("k") or 0
            a["d"] += r.get("d") or 0
            a["a"] += r.get("a") or 0
            a["dmg"] += r.get("dmg") or 0
            a["mins"] += g.get("mins") or 0
            a["csmin"] += r.get("csmin") or 0
            a["vision"] += r.get("vision") or 0
            a["kp"] += r.get("kp") or 0
            if _is_support_game(r):
                s = sup[r["who"]]
                s["n"] += 1
                s["dmg"] += r.get("dmg") or 0
                s["mins"] += g.get("mins") or 0
                s["csmin"] += r.get("csmin") or 0
                s["vision"] += r.get("vision") or 0
                s["kp"] += r.get("kp") or 0
            if (g.get("id") and r.get("who")):
                c = champs[r["who"]].setdefault(r.get("champ") or "?",
                                                {"cid": r.get("cid"), "name": r.get("champ"), "n": 0})
                c["n"] += 1
    for who, c in champs.items():
        for k, v in c.items():
            if v.get("cid") is None and not v.get("name"):
                c.pop(k, None)
    for who in agg:
        agg[who]["mvp"] = per_game_mvp.count(who)
        n = max(1, agg[who]["n"])
        agg[who]["dpm"] = agg[who]["dmg"] / n / max(1.0, agg[who]["mins"] / n)
        sup[who]["dpm"] = sup[who]["dmg"] / max(1.0, sup[who]["mins"])

    cards = []
    for m in MEMBERS:
        a = agg.get(m["key"]) or {}
        if not a.get("n"):
            continue
        stats, ovr, raw = _card_stats(a, sup.get(m["key"]))
        champ = sorted(champs[m["key"]].values(), key=lambda c: -c["n"])
        cards.append({"key": m["key"], "real": m["real"], "name": m["name"], "tag": m["tag"],
                      "opgg": "https://www.op.gg/summoners/kr/" + urllib.parse.quote(m["name"] + "-" + m["tag"]),
                      "games": a["n"], "ovr": ovr, "stats": stats, "raw": raw,
                      "champ": champ[0] if champ else None,
                      "champ2": champ[1] if len(champ) > 1 else None,
                      "line": _card_line(stats, raw), "basis": "squad"})
    cards.sort(key=lambda c: -c["ovr"])
    for i, c in enumerate(cards):
        c["rank"] = i + 1
        c["tier"] = _tier(c["ovr"])
    # 함께한 판이 0인 멤버 — 본인 최근 판으로 계산한 카드를 따로 묶어 뒤에 붙인다
    personal = []
    for m in MEMBERS:
        if (agg.get(m["key"]) or {}).get("n"):
            continue
        c = _personal_card(m, members.get(m["key"]))
        if c:
            personal.append(c)
    personal.sort(key=lambda c: -c["ovr"])
    for i, c in enumerate(personal):
        c["rank"] = i + 1
        c["tier"] = _tier(c["ovr"])
    cards.extend(personal)
    return {"cards": cards, "games": len(per_game_mvp),
            "days": len({g.get("day") for g in games if g.get("day")}),
            "personal": len(personal),
            "basis": "DATA_DIR/squad_history.json 누적 %d판 · 같은 팀 2명 이상 함께 뛴 판만" % len(games),
            "formula": ["ATK = 99×(0.6·min(1,KDA/7.5) + 0.4·min(1,킬관여/88))",
                        "DEF = 99×(1 − (판당 데스−1.8)/7.2)",
                        "DMG = 99×min(1, 분당 딜량/1200)",
                        "VIS = 99×(0.5·min(1,CS/분/9) + 0.5·min(1,평균 시야/90))",
                        "서포터 판 보정 = 서폿 아이템(3865·3866·3867·3869·3870·3871·3876·3877) 또는 CS/분 2.2↓·시야 25↑인 판은 VIS = 99×min(1,시야/100), "
                        "DMG = 99×(0.55·min(1,킬관여/82) + 0.45·min(1,분당 딜/620))로 계산하고 라인 판과 판 수 가중 평균 — 서폿은 CS·딜로 깎지 않는다",
                        "WIN = 99×(0.65·승률 + 0.35·min(1, 경기 MVP 비율/0.45))",
                        "OVR = 0.25·ATK + 0.18·DEF + 0.22·DMG + 0.17·VIS + 0.18·WIN",
                        "등급 = " + TIER_RULE_TEXT,
                        "개인 카드 = 함께한 판이 없는 멤버는 본인 최근 판으로 계산 (ATK·DEF·VIS 산식 동일)",
                        "개인 카드 화력 자리 = 성장(분당 골드 99×min(1,골드/480))",
                        "개인 카드 WIN = 99×승률 (MVP 비율 없음)",
                        "개인 카드 서포터 = CS/분 3↓·시야 40↑이면 성장 99×min(1,골드/420), VIS = 99×min(1,시야/100)"],
            "generated_at": _now_label()}


@app.get("/api/cards")
def api_cards():
    return jsonify(_cards_payload())


# ---------------------------------------------------------------- AI 뉴스
def _news_numbers():
    """오늘 날짜의 실제 경기 + 누적 기록에서만 뉴스 수치를 뽑는다."""
    games = list((_read_history()[0] or {}).values())
    games = [g for g in games if g.get("allies")]
    # 뉴스는 '함께한 판' 이야기라 함께한 판 카드만 쓴다 (개인 최근 판 카드는 기준이 달라 섞으면 수치가 어긋난다)
    cards = [c for c in _cards_payload()["cards"] if c.get("basis", "squad") == "squad"]
    day = today_kst()
    today = [g for g in games if g.get("day") == day]
    today.sort(key=lambda g: g.get("ts") or "")
    last = today[-1] if today else None
    best_today = None
    if last:
        rows = [r for r in last["allies"] if r.get("who")]
        if rows:
            best_today = max(rows, key=lambda r: r.get("rate") or 0)
    wins = sum(1 for g in games if g.get("win"))
    top = cards[0] if cards else None
    return {"day": day, "games": games, "today": today, "last": last,
            "best_today": best_today, "total": len(games), "wins": wins,
            "losses": len(games) - wins,
            "winrate": round(100 * wins / len(games), 1) if games else 0.0,
            "days": len({g.get("day") for g in games if g.get("day")}),
            "cards": cards, "top": top}


def _ko_day(day):
    try:
        d = datetime.strptime(day, "%Y-%m-%d")
        return "%d월 %d일" % (d.month, d.day)
    except Exception:  # noqa: BLE001
        return day or ""


def _ko_time(when):
    """'12/11 01:13' → '01시 13분' (TTS·문장용)."""
    m = re.search(r"(\d{1,2}):(\d{2})", when or "")
    return "%02d시 %02d분" % (int(m.group(1)), int(m.group(2))) if m else (when or "")


def _news_payload():
    n = _news_numbers()
    cards = n["cards"]
    by = {c["key"]: c for c in cards}
    score = lambda k: (by.get(k) or {}).get("ovr", 0)  # noqa: E731
    weakest_dps = min(cards, key=lambda c: c["raw"]["dpm"]) if cards else None
    best_dps = max(cards, key=lambda c: c["raw"]["dpm"]) if cards else None
    best_vision = max(cards, key=lambda c: c["raw"]["vision"]) if cards else None
    most_deaths = max(cards, key=lambda c: c["raw"]["deaths"]) if cards else None
    mvp_leader = max(cards, key=lambda c: c["raw"]["mvp"]) if cards else None

    items = []
    if n["last"]:
        g = n["last"]
        b = n["best_today"]
        who = MEMBER_REAL.get(b["who"], b.get("name")) if b else ""
        items.append({
            "tag": "오늘의 경기",
            "title": "%s %s, %d분 접전 끝에 %s" % (g.get("queue") or "게임",
                                              "%d인방" % len([r for r in g["allies"] if r.get("who")]),
                                              int(round(g.get("mins") or 0)),
                                              "승리" if g.get("win") else "패배"),
            "body": ("%s에 잡힌 한 판. %s 선수가 %s로 평점 %.1f, 팀 내 1위. "
                     "판 길이 %d분, 우리 방 %d명이 같은 팀으로 뛰었다." % (
                         g.get("when") or "", who, b.get("champ") or "-",
                         b.get("rate") or 0, int(round(g.get("mins") or 0)),
                         len([r for r in g["allies"] if r.get("who")])))
        })
    else:
        items.append({"tag": "오늘의 경기", "title": "오늘은 아직 함께 뛴 판이 없습니다",
                      "body": "%s 00:00 이후 우리 방 2명 이상이 같은 팀으로 뛴 판이 아직 잡히지 않았습니다. "
                              "전적이 새로 올라오면 레이더와 함께 자동 반영됩니다." % _ko_day(n["day"])})

    if n["top"]:
        items.append({"tag": "누적 순위",
                      "title": "누적 %d판, 승률 %.1f%% — 종합 1위는 %s(OVR %d)" % (
                          n["total"], n["winrate"], n["top"]["real"], n["top"]["ovr"]),
                      "body": "%d일 동안 %d승 %d패. 능력치 카드 종합 1위는 %s 선수로 OVR %d, "
                              "%s. 2위는 %s(OVR %d)." % (
                                  n["days"], n["wins"], n["losses"], n["top"]["real"], n["top"]["ovr"],
                                  n["top"]["line"],
                                  cards[1]["real"] if len(cards) > 1 else "-",
                                  cards[1]["ovr"] if len(cards) > 1 else 0)})

    if mvp_leader:
        items.append({"tag": "MVP 레이스",
                      "title": "경기 MVP 최다 수상은 %s, %d회" % (mvp_leader["real"], mvp_leader["raw"]["mvp"]),
                      "body": "누적 %d판 가운데 %d번 우리 방 최고 평점. KDA %.2f, 킬관여 %.0f%%, "
                              "분당 딜 %s. 2위는 %s(%d회)." % (
                                  mvp_leader["games"], mvp_leader["raw"]["mvp"], mvp_leader["raw"]["kda"],
                                  mvp_leader["raw"]["kp"], format(mvp_leader["raw"]["dpm"], ","),
                                  sorted(cards, key=lambda c: -c["raw"]["mvp"])[1]["real"] if len(cards) > 1 else "-",
                                  sorted(cards, key=lambda c: -c["raw"]["mvp"])[1]["raw"]["mvp"] if len(cards) > 1 else 0)})

    if best_dps and best_vision:
        items.append({"tag": "기록실",
                      "title": "분당 딜 1위 %s(%s), 시야 1위 %s(%s)" % (
                          best_dps["real"], format(best_dps["raw"]["dpm"], ","),
                          best_vision["real"], best_vision["raw"]["vision"]),
                      "body": "분당 딜량 %s로 %s 선수가 1위, 그 뒤는 %s(%s). 시야 점수는 %s 선수가 %.1f로 가장 높고, "
                              "가장 낮은 쪽은 %s(%.1f). 판당 데스 최다 역시 %s(%.2f)." % (
                                  format(best_dps["raw"]["dpm"], ","), best_dps["real"],
                                  sorted(cards, key=lambda c: -c["raw"]["dpm"])[1]["real"] if len(cards) > 1 else "-",
                                  format(sorted(cards, key=lambda c: -c["raw"]["dpm"])[1]["raw"]["dpm"], ",") if len(cards) > 1 else "-",
                                  best_vision["real"], best_vision["raw"]["vision"],
                                  min(cards, key=lambda c: c["raw"]["vision"])["real"],
                                  min(cards, key=lambda c: c["raw"]["vision"])["raw"]["vision"],
                                  most_deaths["real"] if most_deaths else "-",
                                  most_deaths["raw"]["deaths"] if most_deaths else 0)})

    if weakest_dps:
        items.append({"tag": "이번 주 과제",
                      "title": "%s, 분당 딜 %s로 최하위" % (weakest_dps["real"],
                                                        format(weakest_dps["raw"]["dpm"], ",")),
                      "body": "%d판에서 분당 딜량 %s, 시야 %.1f. 서포터 챔피언 비중이 높아 구조적으로 낮은 수치지만, "
                              "킬관여 %.0f%%는 %d인 중 상위권이라 교전에는 꾸준히 참여하고 있다." % (
                                  weakest_dps["games"], format(weakest_dps["raw"]["dpm"], ","),
                                  weakest_dps["raw"]["vision"], len(cards), weakest_dps["raw"]["kp"])})

    # 방송 대본 — 위 수치만으로 문장을 만든다 (TTS가 그대로 읽으므로 기호 없이)
    d = _ko_day(n["day"])
    script = ["%s 불무중 롤 스쿼드 스포츠 뉴스입니다." % d]
    if n["last"]:
        g, b = n["last"], n["best_today"]
        who = MEMBER_REAL.get(b["who"], b.get("name")) if b else ""
        script.append("오늘의 헤드라인. %s %s, %s %d인방이 %d분 접전 끝에 %s를 거뒀습니다. "
                      "%s 선수가 %s로 평점 %.1f, 이 경기 최고 평점입니다." % (
                          _ko_day(g.get("day")), _ko_time(g.get("when")), g.get("queue") or "게임",
                          len([r for r in g["allies"] if r.get("who")]), int(round(g.get("mins") or 0)),
                          "승리" if g.get("win") else "패배", who, b.get("champ") or "-", b.get("rate") or 0))
    else:
        script.append("오늘의 헤드라인. 오늘은 아직 우리 방이 함께 뛴 판이 잡히지 않았습니다.")
    script.append("누적 전적으로 넘어갑니다. %d일 동안 %d판, %d승 %d패로 승률 %.1f퍼센트." % (
        n["days"], n["total"], n["wins"], n["losses"], n["winrate"]))
    if n["top"]:
        t = n["top"]
        script.append("종합 능력치 1위는 OVR %d의 %s 선수입니다. 평균 KDA %.2f, 킬관여 %.0f퍼센트, "
                      "판당 데스 %.2f, 분당 딜량 %s, 평균 시야 %.1f를 기록했습니다." % (
                          t["ovr"], t["real"], t["raw"]["kda"], t["raw"]["kp"], t["raw"]["deaths"],
                          format(t["raw"]["dpm"], ","), t["raw"]["vision"]))
    if mvp_leader:
        script.append("경기 MVP 최다 수상은 %d회의 %s 선수입니다. KDA %.2f에 킬관여 %.0f퍼센트." % (
            mvp_leader["raw"]["mvp"], mvp_leader["real"], mvp_leader["raw"]["kda"], mvp_leader["raw"]["kp"]))
    if best_dps and best_vision and most_deaths:
        script.append("기록실입니다. 분당 딜량 1위는 %s 선수의 %s, 평균 시야 1위는 %s 선수의 %.1f입니다. "
                      "반대로 판당 데스가 가장 많은 선수는 %s, %.2f데스입니다." % (
                          best_dps["real"], format(best_dps["raw"]["dpm"], ","),
                          best_vision["real"], best_vision["raw"]["vision"],
                          most_deaths["real"], most_deaths["raw"]["deaths"]))
    if weakest_dps:
        script.append("%s 선수는 분당 딜량 %s로 팀 내 최하위지만, 킬관여 %.0f퍼센트로 교전 참여는 꾸준합니다." % (
            weakest_dps["real"], format(weakest_dps["raw"]["dpm"], ","), weakest_dps["raw"]["kp"]))
    script.append("이상 %s 불무중 롤 스쿼드 스포츠 뉴스였습니다. 다음 브리핑에서 만나겠습니다." % d)
    script_text = " ".join(script)

    meta = dict(NEWS_AUDIO)
    try:                              # 로컬에 news_meta.json 이 있으면 그 값을 우선한다
        with open(NEWS_META, encoding="utf-8") as f:
            meta.update(json.load(f) or {})
    except Exception:  # noqa: BLE001
        pass
    audio = {"url": meta.get("file") or "news.mp3", "available": bool(meta.get("duration")),
             "date": meta.get("date"), "duration": meta.get("duration"),
             "voice": meta.get("voice"), "bytes": meta.get("bytes"),
             "matches_today": meta.get("date") == n["day"]}

    feature = None
    if n["last"] and n["best_today"]:
        b = n["best_today"]
        feature = {"real": MEMBER_REAL.get(b["who"], b.get("name")),
                   "name": b.get("name"), "tag": b.get("tag"),
                   "champ": b.get("champ"), "cid": b.get("cid"),
                   "k": b.get("k"), "d": b.get("d"), "a": b.get("a"),
                   "rate": b.get("rate"), "dshare": b.get("dshare"), "vision": b.get("vision"),
                   "win": bool(n["last"].get("win")), "mins": n["last"].get("mins"),
                   "queue": n["last"].get("queue"), "when": n["last"].get("when")}
    try:
        wd = "월화수목금토일"[datetime.strptime(n["day"], "%Y-%m-%d").weekday()]
        y, mo, d2 = n["day"].split("-")
        date_long = "%s년 %s월 %s일 %s요일" % (y, mo, d2, wd)
    except Exception:  # noqa: BLE001
        date_long = n["day"]
    issue = {"no": n["days"], "label": "제 %d호" % n["days"], "date_long": date_long,
             "price": "구독료: 1승"}
    facts = []
    if n["total"]:
        facts.append("누적 %d판 %d승 %d패 · 승률 %.1f%%" % (n["total"], n["wins"], n["losses"], n["winrate"]))
        facts.append("%d일 집계 · 하루 평균 %.1f판" % (n["days"], n["total"] / max(1, n["days"])))
    if best_dps:
        facts.append("분당 딜 1위 %s %s" % (best_dps["real"], format(best_dps["raw"]["dpm"], ",")))
    if best_vision:
        facts.append("시야 1위 %s %.1f" % (best_vision["real"], best_vision["raw"]["vision"]))
    if mvp_leader:
        facts.append("경기 MVP 1위 %s %d회" % (mvp_leader["real"], mvp_leader["raw"]["mvp"]))

    return {"day": n["day"], "day_label": _ko_day(n["day"]), "facts": facts,
            "feature": feature, "paper": issue,
            "headline": items[0]["title"], "items": items, "script": script,
            "script_text": script_text, "audio": audio,
            "stats": {"total": n["total"], "wins": n["wins"], "losses": n["losses"],
                      "winrate": n["winrate"], "days": n["days"],
                      "today_games": len(n["today"])},
            "generated_at": _now_label()}


@app.get("/api/news")
def api_news():
    return jsonify(_news_payload())


# ======================================================================
#  LoL e스포츠 일정 · 최근 경기 (api/esports)
#  · 네이버 e스포츠 공식 일정 API(gameCode=lol)를 날짜·월 단위로 읽어 캐시한다
#    (lolesports 공식 API 는 현재 403 — 네이버가 한국어 팀명·라운드·세트 스코어를 준다)
#  · 3시간 캐시(DATA_DIR/esports_cache.json) — 실패하면 마지막 캐시를 그대로 돌려준다
#  · 없는 일정은 만들지 않는다: 비시즌이면 "다음 경기 미등록"으로 그대로 보여준다
# ======================================================================
ESPORTS_PATH = os.path.join(DATA_DIR, "esports_cache.json")
ESPORTS_TTL = 3 * 3600
ESPORTS_DEADLINE = 7.0
ESPORTS_API = "https://esports-api.game.naver.com/service/v2/schedule"
ESPORTS_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/122.0 Safari/537.36",
    "Accept": "application/json",
}
ESPORTS_LEAGUE = {
    "lck": "LCK", "lck_cl": "LCK CL", "lck_cup": "LCK 컵", "lpl": "LPL", "lec": "LEC",
    "lcs": "LCS", "lta": "LTA", "ltan": "LTA N", "ltas": "LTA S", "worlds": "월즈",
    "msi": "MSI", "ewc_lol": "EWC", "kespa": "KeSPA", "first_stand": "First Stand",
}
ESPORTS_LOCK = threading.Lock()
ESPORTS_BUSY = [False]
ESPORTS_DAY_BACK = 2       # 오늘 결과가 늦게 확정되는 것까지 잡으려고 이틀 전부터 본다
ESPORTS_DAY_AHEAD = 14     # 앞으로 2주 일정
ESPORTS_MONTHS_BACK = 6    # LCK 최근 경기 — 이번 달 포함 6개월


def _esp_league(lid):
    """leagueId("lck_2026_cup" 등) → 짧은 리그 라벨("LCK 컵")."""
    parts = [p for p in str(lid or "").split("_") if p and not re.fullmatch(r"\d{4}", p)]
    while parts and re.fullmatch(r"s\d+", parts[-1]):
        parts.pop()
    key = "_".join(parts)
    if key in ESPORTS_LEAGUE:
        return ESPORTS_LEAGUE[key]
    return key.upper() if key else "LoL"


def _esp_match(m):
    """네이버 일정 응답 한 경기 → 화면에 쓰는 필드만."""
    start = m.get("startDate")
    if not isinstance(start, (int, float)) or start <= 0:
        return None
    dt = datetime.fromtimestamp(start / 1000.0, KST)
    st = {"RESULT": "result", "ONGOING": "live"}.get(str(m.get("matchStatus") or ""), "before")
    home = m.get("homeTeam") or {}
    away = m.get("awayTeam") or {}
    return {"id": m.get("gameId") or "%d-%s" % (start, m.get("leagueId")),
            "d": dt.strftime("%m/%d"), "t": dt.strftime("%H:%M"),
            "day": dt.strftime("%Y-%m-%d"), "ts": int(start // 1000),
            "lg": _esp_league(m.get("leagueId")), "rd": (m.get("title") or "").strip(),
            "a": (home.get("nameAcronym") or home.get("name") or "").strip(),
            "b": (away.get("nameAcronym") or away.get("name") or "").strip(),
            "sa": m.get("homeScore"), "sb": m.get("awayScore"),
            "win": str(m.get("winner") or "").upper(), "st": st}


def _esp_get(session, path, params):
    """한 날짜(또는 한 달)의 롤 경기만 정리해 돌려준다. 실패하면 None."""
    try:
        r = session.get(ESPORTS_API + path, params=params, headers=ESPORTS_HEADERS, timeout=6)
        r.raise_for_status()
        content = (r.json() or {}).get("content")
    except Exception:  # noqa: BLE001
        return None
    if isinstance(content, dict):
        raw = content.get("matches") or []
    elif isinstance(content, list):
        raw = content
    else:
        return None
    rows = []
    for m in raw:
        if not isinstance(m, dict):
            continue
        if str(m.get("gameCode") or "lol") != "lol":
            continue               # 배그 같은 다른 종목 일정은 싣지 않는다
        row = _esp_match(m)
        if row:
            rows.append(row)
    rows.sort(key=lambda r: r["ts"])
    return rows


def _read_esports():
    try:
        with open(ESPORTS_PATH, encoding="utf-8") as f:
            raw = json.load(f)
    except Exception:  # noqa: BLE001
        return {}
    return raw if isinstance(raw, dict) else {}


def _write_esports(cache):
    tmp = ESPORTS_PATH + ".tmp"
    with ESPORTS_LOCK:
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(cache, f, ensure_ascii=False)
        os.replace(tmp, ESPORTS_PATH)


def _esp_months(base, back, ahead=3):
    """이번 달 기준 back 개월 전 ~ ahead 개월 뒤의 'YYYY-MM' 목록."""
    months = []
    for k in range(-back, ahead + 1):
        y, m = base.year, base.month + k
        y += (m - 1) // 12
        m = (m - 1) % 12 + 1
        months.append("%04d-%02d" % (y, m))
    return months


def _esports_refresh(cache=None):
    """날짜·월 단위로 캐시를 채운다 (한 번에 4개씩, 정해진 시간 안에서만)."""
    import requests
    cache = cache if isinstance(cache, dict) else _read_esports()
    days = cache.get("days") if isinstance(cache.get("days"), dict) else {}
    months = cache.get("months") if isinstance(cache.get("months"), dict) else {}
    now = time.time()
    today = datetime.now(KST).date()
    stamp, month_stamp = today.isoformat(), today.strftime("%Y-%m")
    jobs = []
    for i in range(-ESPORTS_DAY_BACK, ESPORTS_DAY_AHEAD + 1):
        key = (today + timedelta(days=i)).isoformat()
        ttl = 24 * 3600 if key < stamp else ESPORTS_TTL
        ent = days.get(key) or {}
        if ent.get("ok") and (now - (ent.get("at") or 0)) < ttl:
            continue
        jobs.append(("days", key, "/day", {"day": key, "gameCode": "lol"}))
    for key in _esp_months(today.replace(day=1), ESPORTS_MONTHS_BACK):
        ttl = 24 * 3600 if key < month_stamp else ESPORTS_TTL
        ent = months.get(key) or {}
        if ent.get("ok") and (now - (ent.get("at") or 0)) < ttl:
            continue
        jobs.append(("months", key, "/month", {"month": key, "topLeagueId": "lck"}))
    if not jobs:
        return cache
    session = requests.Session()
    got = 0
    end = time.time() + ESPORTS_DEADLINE
    pool = ThreadPoolExecutor(max_workers=4)
    try:
        futs = {pool.submit(_esp_get, session, path, params): (kind, key)
                for kind, key, path, params in jobs}
        try:
            for fut in as_completed(futs, timeout=max(0.3, end - time.time())):
                kind, key = futs[fut]
                try:
                    rows = fut.result()
                except Exception:  # noqa: BLE001
                    continue
                if rows is None:
                    continue        # 이번에 못 받은 칸은 다음에 다시 (있던 캐시는 그대로)
                (days if kind == "days" else months)[key] = {"at": time.time(), "ok": True,
                                                             "matches": rows}
                got += 1
        except FuturesTimeoutError:
            pass
    finally:
        pool.shutdown(wait=False, cancel_futures=True)
    cache["days"], cache["months"] = days, months
    if got:
        cache["updated"] = time.time()
    _write_esports(cache)
    return cache


def _esports_background():
    """묵은 캐시는 지금 값을 먼저 쓰고, 갱신은 뒤에서 한 번만."""
    if ESPORTS_BUSY[0]:
        return
    ESPORTS_BUSY[0] = True

    def work():
        try:
            _esports_refresh(_read_esports())
        except Exception:  # noqa: BLE001
            pass
        finally:
            ESPORTS_BUSY[0] = False

    threading.Thread(target=work, daemon=True).start()


def _esports_snapshot(wait=0.0):
    """캐시 스냅숏. 비었으면 wait 초만큼 기다려 받아 온다(첫 초기 데이터용).
    값이 있는데 3시간이 지났으면 지금 값을 돌려주고 갱신은 뒤에서 한다."""
    cache = _read_esports()
    if not cache.get("days"):
        if wait > 0:
            th = threading.Thread(target=_esports_refresh, args=(cache,), daemon=True)
            th.start()
            th.join(wait)
            cache = _read_esports() or cache
        return cache
    if (time.time() - (cache.get("updated") or 0)) > ESPORTS_TTL:
        _esports_background()
    return cache


def _esports_payload(full=False, wait=0.0):
    cache = _esports_snapshot(wait)
    now = time.time()
    by_id = {}
    for ent in (cache.get("days") or {}).values():
        for m in ent.get("matches") or []:
            by_id[m["id"]] = m
    for ent in (cache.get("months") or {}).values():
        for m in ent.get("matches") or []:
            by_id.setdefault(m["id"], m)
    rows = []
    for m in by_id.values():
        st = m.get("st") or "before"
        if st != "result" and m.get("ts", 0) < now - 3 * 3600:
            st = "result"          # 결과 갱신이 늦은 판 — 시작한 지 오래됐으면 결과로 본다
        rows.append(dict(m, st=st))
    rows.sort(key=lambda r: r["ts"])
    upcoming = [m for m in rows if m["st"] != "result" and m["ts"] >= now - 3600]
    recent = [m for m in reversed(rows) if m["st"] == "result"]
    month_keys = sorted((cache.get("months") or {}).keys())
    n = 12 if full else 6
    out = {"ok": bool(rows),
           "source": "네이버 e스포츠 공식 일정",
           "updated": (datetime.fromtimestamp(cache["updated"], KST).strftime("%m/%d %H:%M")
                       if cache.get("updated") else ""),
           "now": datetime.now(KST).strftime("%m/%d %H:%M"),
           "state": "on" if upcoming else "off",
           "next": upcoming[:n],
           "recent": recent[:n],
           "lck_next": sum(1 for m in upcoming if m["lg"] == "LCK"),
           "checked": ("%s ~ %s" % (month_keys[0], month_keys[-1])) if month_keys else ""}
    return out


def _esports_compact(esp):
    """api/load 에 실을 몫 — 날짜·시간·리그·라운드·팀·스코어·시각만 배열로 (64KB 안)."""
    if not isinstance(esp, dict) or not esp.get("ok"):
        return None

    def row(m):
        return [m.get("d"), m.get("t"), m.get("lg"), m.get("rd"), m.get("a"), m.get("b"),
                m.get("sa"), m.get("sb"), m.get("st"), m.get("day")]

    return {"state": esp.get("state"), "source": esp.get("source"),
            "updated": esp.get("updated"), "checked": esp.get("checked"),
            "next": [row(m) for m in esp.get("next") or []],
            "recent": [row(m) for m in esp.get("recent") or []]}


@app.get("/api/esports")
def api_esports():
    return jsonify(_esports_payload(full=True, wait=8.0))



# ======================================================================
#  LoL 공식 한국어 패치 노트 (api/patch)
#  · leagueoflegends.com 의 Next.js 데이터(__NEXT_DATA__)를 그대로 읽는다
#  · 3시간 캐시(DATA_DIR/patch_cache.json) — 실패하면 마지막 캐시를 그대로 돌려준다
# ======================================================================
PATCH_PATH = os.path.join(DATA_DIR, "patch_cache.json")
PATCH_TTL = 3 * 3600
PATCH_LIST = "https://www.leagueoflegends.com/ko-kr/news/tags/patch-notes/"
PATCH_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/122.0 Safari/537.36",
    "Accept-Language": "ko-KR,ko;q=0.9",
    "Accept": "text/html,application/xhtml+xml",
}


def _patch_next(html_text):
    import json as _json
    m = re.search(r'<script id="__NEXT_DATA__" type="application/json">(.*?)</script>', html_text, re.S)
    if not m:
        return None
    try:
        return _json.loads(m.group(1))
    except Exception:  # noqa: BLE001
        return None


def _ptxt(s):
    s = re.sub(r"<br\s*/?>", " ", s or "", flags=re.I)
    s = re.sub(r"<[^>]+>", "", s)
    return html.unescape(s).replace("\xa0", " ").strip()


def _patch_kind(ctx):
    up, down = ctx.count("상향"), ctx.count("하향")
    if up and down:
        return "adjust"
    if up:
        return "buff"
    if down:
        return "nerf"
    return "change"


def _patch_sections(body):
    parts = re.split(r'<header class="header-primary"><h2[^>]*>(.*?)</h2></header>', body, flags=re.S)
    out = {}
    for i in range(1, len(parts), 2):
        out[_ptxt(parts[i])] = parts[i + 1]
    return out


def _patch_fetch():
    import requests
    s = requests.Session()
    r = s.get(PATCH_LIST, timeout=5, headers=PATCH_HEADERS)
    r.raise_for_status()
    d = _patch_next(r.text)
    items = (((d or {}).get("props", {}).get("pageProps", {}).get("page", {})
              .get("blades") or [{}])[3 - 1].get("items")) if d else None
    if not items:
        for b in (d or {}).get("props", {}).get("pageProps", {}).get("page", {}).get("blades", []):
            if b.get("items"):
                items = b["items"]
                break
    if not items:
        raise RuntimeError("no patch list")
    art = None
    for it in items:
        if "패치 노트" in (it.get("title") or ""):
            art = it
            break
    if not art:
        raise RuntimeError("no patch note item")
    url = art.get("action", {}).get("payload", {}).get("url") or ""
    if url.startswith("/"):
        url = "https://www.leagueoflegends.com" + url
    title = art.get("title") or ""
    m = re.search(r"(\d+\.\d+)", title)
    num = m.group(1) if m else ""
    published = (art.get("publishedAt") or "")[:10]
    desc = art.get("description")
    summary = _ptxt(desc.get("body")) if isinstance(desc, dict) else ""
    if not summary and isinstance(desc, str):
        summary = _ptxt(desc)

    r2 = s.get(url, timeout=6, headers=PATCH_HEADERS)
    r2.raise_for_status()
    d2 = _patch_next(r2.text)
    body = ""
    for b in (d2 or {}).get("props", {}).get("pageProps", {}).get("page", {}).get("blades", []):
        rt = b.get("richText") or {}
        if rt.get("body"):
            body = rt["body"]
            break
    sec = _patch_sections(body) if body else {}

    champions = []
    for blk in re.split(r'<div class="patch-change-block', sec.get("챔피언", ""))[1:]:
        h3 = re.search(r"<h3[^>]*>(.*?)</h3>", blk, re.S)
        if not h3:
            continue
        q = re.search(r'<blockquote[^>]*>(.*?)</blockquote>', blk, re.S)
        ctx = _ptxt(q.group(1)) if q else ""
        abilities = [_ptxt(x) for x in re.findall(
            r'<h4[^>]*class="change-detail-title[^"]*"[^>]*>(.*?)</h4>', blk, re.S)]
        champions.append({"name": _ptxt(h3.group(1)), "kind": _patch_kind(ctx),
                          "abilities": [a for a in abilities if a][:4],
                          "note": ctx[:120]})

    items_out = []
    for blk in re.split(r'<div class="patch-change-block', sec.get("아이템", ""))[1:]:
        h3 = re.search(r"<h3[^>]*>(.*?)</h3>", blk, re.S)
        if not h3:
            continue
        q = re.search(r'<blockquote[^>]*>(.*?)</blockquote>', blk, re.S)
        ctx = _ptxt(q.group(1)) if q else ""
        items_out.append({"name": _ptxt(h3.group(1)), "kind": _patch_kind(ctx), "note": ctx[:110]})

    skins, seen = [], set()
    for nm in re.findall(r"<h4[^>]*>(.*?)</h4>", sec.get("앞으로 나올 스킨 및 크로마", ""), re.S):
        t = _ptxt(nm)
        if t and t not in seen:
            seen.add(t)
            skins.append(t)

    systems = []
    for name, html_part in sec.items():
        if name in ("챔피언", "아이템", "앞으로 나올 스킨 및 크로마", "패치 하이라이트"):
            continue
        first_p = re.search(r"<p>(.*?)</p>", html_part, re.S)
        note = _ptxt(first_p.group(1))[:130] if first_p else ""
        systems.append({"name": name, "note": note})

    counts = {"buff": 0, "nerf": 0, "adjust": 0, "change": 0}
    for c in champions:
        counts[c["kind"]] += 1

    return {"ok": True, "patch": num, "title": title, "date": published,
            "date_label": published.replace("-", ".") if published else "",
            "url": url, "summary": summary,
            "counts": counts, "champions": champions[:18],
            "champion_total": len(champions), "items": items_out[:6],
            "systems": systems[:6], "skins": skins[:10],
            "note": "버프·너프 표시는 공식 문단에 적힌 '상향/하향' 표현을 기준으로 정리했습니다.",
            "fetched_at": datetime.now(KST).strftime("%m.%d %H:%M")}


@app.get("/api/patch")
def api_patch():
    force = (request.args.get("force") or "") in ("1", "true", "yes")
    cached = None
    try:
        with open(PATCH_PATH, encoding="utf-8") as f:
            cached = json.load(f)
    except Exception:  # noqa: BLE001
        cached = None
    fresh = bool(cached and cached.get("data") and time.time() - (cached.get("_ts") or 0) < PATCH_TTL)
    if fresh and not force:
        data = dict(cached["data"])
        data["cached"] = True
        return jsonify(data)
    try:
        data = _patch_fetch()
        try:
            tmp = PATCH_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"_ts": time.time(), "data": data}, f, ensure_ascii=False)
            os.replace(tmp, PATCH_PATH)
        except Exception:  # noqa: BLE001
            pass
        data["cached"] = False
        return jsonify(data)
    except Exception as e:  # noqa: BLE001
        if cached and cached.get("data"):
            data = dict(cached["data"])
            data["cached"] = True
            data["stale"] = True
            data["message"] = "패치 노트를 새로 받지 못해 저장해 둔 내용을 보여줍니다."
            return jsonify(data)
        return jsonify({"ok": False, "message": "패치 노트를 불러오지 못했어요. 잠시 뒤 다시 확인해 주세요.",
                        "error": type(e).__name__})


# ---- 홈 화면 앱 아이콘용 웹앱 매니페스트 -------------------------------------
# 미니앱 정적 폴더는 css/gif/jpg/js/m4a/mp3/png/svg/ttf/webp/woff 만 올려서
# manifest.webmanifest 는 배포되지 않는다(같은 폴더의 manifest.webmanifest 는 내용 참고용 사본).
# 그래서 매니페스트는 이 라우트가 application/manifest+json 으로 내려준다.
# start_url·scope 는 일부러 넣지 않는다: 이 주소가 <페이지>/api/manifest 라서 상대 경로로 적으면
# 실제 페이지가 범위 밖이 된다. 둘 다 비우면 브라우저가 "매니페스트를 링크한 문서의 주소"를
# start_url 로 쓰고, 범위도 그 폴더가 된다(둘 다 설치 조건을 그대로 만족).
# 아이콘은 매니페스트 주소 기준 ../ → 페이지 폴더의 png 파일을 그대로 가리킨다.
PWA_MANIFEST = {
    "name": "불무중 롤 전적",
    "short_name": "불무중 롤",
    "display": "standalone",
    "background_color": "#0b0f17",
    "theme_color": "#0b0f17",
    "lang": "ko",
    "dir": "ltr",
    "icons": [
        {"src": "../app-icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
        {"src": "../app-icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"},
    ],
}


@app.get("/api/manifest")
def api_manifest():
    return app.response_class(_json_bytes(PWA_MANIFEST), mimetype="application/manifest+json")


if __name__ == "__main__":
    app.run(debug=True)
