# 불무중 롤 전적

중학교 때부터 9년째 같이 게임하는 친구들의 협곡(LoL)·롤체(TFT) 전적을 모아 보여 주는 사이트입니다.
사이트 개발자: **이병찬**

- 사이트: https://bchanwow1015.github.io/Bulmu/
- 협곡 9계정 · 롤체 10계정(`날 두#CR7` 포함)
- 같은 팀(롤체는 같은 판)에 우리 멤버 2명 이상이 함께한 판만 기록합니다.
- 베스트/워스트·오늘의 신은 **KST 하루 기준**, 전적은 영구 누적입니다.
- 데이터·AI 뉴스·패치노트·LCK 일정·실시간 레이더는 피클 앱에서 만들던 미니앱과 같은 로직입니다.

## 자동 갱신

`.github/workflows/update.yml` 이 **5분마다** 돌며 `scripts/build_site_data.py` 로
`data.json`(전적·카드·뉴스·패치·일정·레이더·롤체)과 `live.json`·`cards.json`·`news.json`·`patch.json`·`esports.json`,
`tft/matches/<matchId>.json` 을 새로 만들어 `data/` 캐시와 함께 커밋합니다. GitHub Pages 는 그 커밋을 그대로 배포합니다.

```
scripts/squad_app.py       미니앱 백엔드 사본 (fow.lol · MetaTFT 수집 로직 그대로)
scripts/build_site_data.py 그 백엔드의 라우트를 그대로 호출해 정적 JSON 을 떠 둔다
data/                      누적 기록·캐시 (커밋해 다음 실행이 이어받는다)
index.html                 화면 (data.json 을 fetch 해서 그린다)
```

## 직접 돌려 보기

```bash
pip install flask requests
python scripts/build_site_data.py      # data.json 등 생성
python -m http.server 8000             # http://localhost:8000
```

출처: 전적 [fow.lol](https://www.fow.lol) · 롤체 [MetaTFT](https://metatft.com) · 일정 네이버 e스포츠
