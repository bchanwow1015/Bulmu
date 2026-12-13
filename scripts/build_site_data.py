#!/usr/bin/env python3
"""불무중 롤 전적 — 정적 사이트(GitHub Pages)용 데이터 빌더.

미니앱 백엔드(`scripts/squad_app.py`, 원본 `work/lol-squad/app.py` 사본)를 그대로 불러와
Flask 테스트 클라이언트로 **같은 라우트를 그대로 호출**하고, 그 응답을 정적 파일로 떠 둔다.
  /api/load   → data.json          (전적 + 카드·뉴스·패치·일정·레이더·롤체가 한 덩어리)
  /api/live   → live.json          (실시간 레이더)
  /api/cards  → cards.json
  /api/news   → news.json
  /api/patch  → patch.json
  /api/esports→ esports.json
  /api/tft/match/<mid> → tft/matches/<mid>.json  (펼친 롤체 판 로비 1~8위)

상태 파일(누적 기록·캐시)은 `data/` 에 두고 함께 커밋해 다음 실행이 이어받는다.
외부 피클 CLI 없이 python3 + flask + requests 만으로 돈다 (GitHub Actions ubuntu-latest).
"""
import json
import os
import pathlib
import sys
import time
import traceback

ROOT = pathlib.Path(__file__).resolve().parents[1]
STATE = ROOT / "data"
STATE.mkdir(parents=True, exist_ok=True)

# 상태 폴더·시간대는 app.py 를 import 하기 전에 정해져야 한다 (모듈 상단에서 읽는다)
os.environ["DATA_DIR"] = str(STATE)
os.environ["TZ"] = "Asia/Seoul"
try:
    time.tzset()
except Exception:  # noqa: BLE001  (tzset 은 유닉스에만 있다)
    pass

sys.path.insert(0, str(ROOT / "scripts"))
import squad_app as S  # noqa: E402

# 미니앱 백엔드는 요청 하나의 초기 데이터 64KB 한도 때문에 경기 보드를 3~7판으로 덜어낸다(app.py 의
# LOAD_SOFT_LIMIT). 정적 파일로 내려 주는 여기서는 그 한도가 없다 — 쌓아 둔 판(경기 보드·롤체 피드)을
# 하나도 덜지 않고 그대로 싣는다. 화면 코드는 그대로라, 보이는 내용은 미니앱이 보여 주던 것과 같고
# 잘려 나가던 판까지 이어진다.
S.LOAD_SOFT_LIMIT = 4_000_000

OUT_JSON = {
    "data.json": "/api/load",
    "live.json": "/api/live?force=1",
    "cards.json": "/api/cards",
    "news.json": "/api/news",
    "patch.json": "/api/patch",
    "esports.json": "/api/esports",
}


def write_atomic(path, body: bytes):
    """바뀐 게 없으면 쓰지 않는다 — 커밋이 매번 지저분해지지 않게."""
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        if path.exists() and path.read_bytes() == body:
            return False
    except Exception:  # noqa: BLE001
        pass
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_bytes(body)
    os.replace(tmp, path)
    return True


def call(client, path, expect_json=True):
    r = client.get(path)
    body = r.get_data()
    ok = r.status_code == 200
    if expect_json:
        try:
            json.loads(body.decode("utf-8"))
        except Exception:  # noqa: BLE001
            ok = False
    print("  %-22s %s  %6d bytes" % (path, r.status_code, len(body)))
    return ok, body


def main():
    started = time.time()
    client = S.app.test_client()
    written = []

    # 1) 협곡·롤체 전적 — 이 요청이 fow.lol 갱신 + MetaTFT refresh/lookup + 누적 기록 갱신을 스스로 돌린다
    ok, body = call(client, "/api/load")
    have_members = False
    if ok:
        try:
            payload = json.loads(body.decode("utf-8"))
            have_members = bool(payload.get("members"))
            if have_members:
                # 화면이 '몇 분 전 갱신'을 그리려면 지금 시각이 필요하다 — 서버 타임존·브라우저 타임존과
                # 무관하게 맞도록 epoch 초를 함께 실어 보낸다 (app.py 의 fetched_at 은 사람이 읽는 문자열).
                payload["fetched_ts"] = int(time.time())
                body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        except Exception:  # noqa: BLE001
            have_members = False
    if have_members:
        if write_atomic(ROOT / "data.json", body):
            written.append("data.json")
    else:
        # 전적을 못 받았다 — 이번 실행에서는 기존 data.json 을 그대로 둔다(빈 화면으로 덮지 않는다)
        print("WARN: /api/load 에 members 가 없습니다 — data.json 은 이전 값을 유지합니다.")

    # 백그라운드로 띄워 둔 수집(롤체 로비·e스포츠 일정)이 캐시를 마저 쓸 시간을 조금 준다
    time.sleep(2)

    # 2) 나머지 화면 조각들
    for name, path in OUT_JSON.items():
        if name == "data.json":
            continue
        try:
            ok, body = call(client, path)
            if ok and write_atomic(ROOT / name, body):
                written.append(name)
        except Exception:  # noqa: BLE001
            print("  %-22s 실패" % path)
            traceback.print_exc()

    # 3) 롤체 판 로비 상세 — 접혀 있던 카드를 펼 때 쓰는 파일들
    try:
        mids = sorted((S._tft_lobbies_read() or {}).keys())
    except Exception:  # noqa: BLE001
        mids = []
    made = 0
    for mid in mids:
        key = str(mid)
        if not key.isdigit():
            continue
        try:
            ok, body = call(client, "/api/tft/match/%s" % key)
            if ok and write_atomic(ROOT / "tft" / "matches" / (key + ".json"), body):
                written.append("tft/matches/%s.json" % key)
            made += 1
        except Exception:  # noqa: BLE001
            continue

    # 4) 오래된 로비 파일 정리 — tft_matches.json 에서 사라진 판은 정적 파일도 지운다
    try:
        keep = {str(k) + ".json" for k in mids}
        for p in (ROOT / "tft" / "matches").glob("*.json"):
            if p.name not in keep:
                p.unlink()
    except Exception:  # noqa: BLE001
        pass

    print("완료: %.1f초 · 쓴 파일 %d개 (롤체 로비 %d판)" % (time.time() - started, len(written), made))
    if not have_members and not (ROOT / "data.json").exists():
        print("ERROR: data.json 을 만들지 못했습니다.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
