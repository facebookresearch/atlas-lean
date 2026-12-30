"""`autoform board status`, on fixture lists with gh mocked: the stages, takeovers and merge areas of the in-progress
list, and with --mine the pull requests you opened and the reviews you hold."""

from __future__ import annotations

import json
from contextlib import AbstractContextManager
from pathlib import Path

import pytest

from autoform_cli import __main__ as cli, board, github
from autoform_cli.picker import SNAPSHOT, STAGES, Failure
from tests.in_progress_fixture import Frozen, ago, row, write

URL = "https://github.com/facebookresearch/atlas-lean/pull/"
STATS = {"count": dict(zip(STAGES, (1, 0, 0, 1, 0, 1, 1, 1))),
         "median_age_hours": dict(zip(STAGES, (5.0, None, None, 1.0, None, 4.0, 2.0, 3.0))), "takeover": 1}
# #6's holder opened it 25 hours ago: lapsed since the list was built, so the area shows as free.
HOLDERS = {"graph": None, "lean": {"pr": 9, "author": "carol", "since": ago(hours=2)},
           "wiki": {"pr": 6, "author": "dave", "since": ago(hours=25)}}
ROWS = [row(1, "awaiting-author", takeover=True),
        row(2, "ongoing-review", author="bob", waiting_on=["alice"],
            review={"claimed_by": "ALICE", "verdict": None, "at": None}),
        row(3, "awaiting-review", author="bob"),
        row(4, "ready-to-merge", author="Alice"),
        row(5, "in-work", author="carol", waiting_on=["carol\x1b[2J"])]


@pytest.fixture
def data(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    monkeypatch.setattr(board, "datetime", Frozen)

    def logged_out() -> str:
        raise Failure("gh could not run")

    monkeypatch.setattr(github, "login", logged_out)
    return write(tmp_path / "data", ROWS, stats=STATS, merge_tasks=HOLDERS)


def status(capsys: pytest.CaptureFixture[str], data: Path, *flags: str) -> tuple[int, str, str]:
    code = cli.main(["board", "status", "--data", str(data), *flags])
    out, err = capsys.readouterr()
    return code, out, err


def test_counts_the_open_pull_requests_by_stage_and_names_each_merge_areas_holder(
    data: Path, capsys: pytest.CaptureFixture[str], no_side_effects: AbstractContextManager[None]
) -> None:
    with no_side_effects:
        code = cli.main(["board", "status", "--data", str(data)])
    out, err = capsys.readouterr()
    assert (code, err) == (0, "")
    assert out.splitlines() == [
        f"Work in progress as of {ago(minutes=10)} (in-progress.json is 10 min old), by stage:",
        "  in-work                 1  median 5.0 h in stage",
        "  merging                 0",
        "  awaiting-dependency     0",
        "  awaiting-author         1  median 1.0 h in stage",
        "  needs-maintainer        0",
        "  ready-to-merge          1  median 4.0 h in stage",
        "  ongoing-review          1  median 2.0 h in stage",
        "  awaiting-review         1  median 3.0 h in stage",
        "Can be taken over: 1",
        f"Merge tasks as of {ago(minutes=10)}, {SNAPSHOT} (docs/infra/merging.md#merge-tasks):",
        "  graph: free",
        f"  lean: #9 by carol since {ago(hours=2)} {URL}9",
        "  wiki: free",
    ]


def test_json_is_one_object(data: Path, capsys: pytest.CaptureFixture[str]) -> None:
    code, out, _ = status(capsys, data, "--json")
    assert code == 0
    assert json.loads(out) == {"indexed_through": ago(minutes=10), "in_progress_age_minutes": 10, "stats": STATS,
                               "merge_tasks": {"graph": None, "lean": HOLDERS["lean"], "wiki": None}}


def test_mine_adds_your_pull_requests_and_the_reviews_you_hold(data: Path, capsys: pytest.CaptureFixture[str]) -> None:
    # Logins match whatever their case; the longest in its stage comes first.
    code, out, _ = status(capsys, data, "--mine", "--login", "alice")
    assert code == 0
    assert out.splitlines()[-4:] == [
        "Yours (alice), longest in their stage first:",
        f"  #4 ready-to-merge since {ago(hours=4)} (author), waiting on maintainers: {URL}4",
        f"  #2 ongoing-review since {ago(hours=2)} (reviewer), waiting on you: {URL}2",
        f"  #1 awaiting-author since {ago(hours=1)} (author), waiting on you: {URL}1",
    ]
    code, out, _ = status(capsys, data, "--mine", "--login", "carol")
    assert out.splitlines()[-1] == f"  #5 in-work since {ago(hours=5)} (author), waiting on carol\\x1b[2J: {URL}5"
    code, out, _ = status(capsys, data, "--mine", "--login", "erin")
    assert out.splitlines()[-1] == "Yours (erin): no open pull request you opened, and no review you hold."


def test_mine_takes_your_login_from_gh(data: Path, capsys: pytest.CaptureFixture[str],
                                       monkeypatch: pytest.MonkeyPatch) -> None:
    assert status(capsys, data, "--mine") == (1, "", "error: gh could not run\n")
    monkeypatch.setattr(github, "login", lambda: "bob")
    code, out, _ = status(capsys, data, "--mine", "--json")
    report = json.loads(out)
    assert (code, report["login"]) == (0, "bob")
    assert report["mine"] == [
        {"number": 3, "role": "author", "stage": "awaiting-review", "since": ago(hours=3), "waiting_on": [],
         "url": f"{URL}3"},
        {"number": 2, "role": "author", "stage": "ongoing-review", "since": ago(hours=2), "waiting_on": ["alice"],
         "url": f"{URL}2"},
    ]
    code, out, _ = status(capsys, data, "--mine")
    assert out.splitlines()[-2:] == [
        f"  #3 awaiting-review since {ago(hours=3)} (author), waiting on any reviewer: {URL}3",
        f"  #2 ongoing-review since {ago(hours=2)} (author), waiting on alice: {URL}2",
    ]


def test_an_old_list_says_so_and_what_it_does_not_hold(tmp_path: Path, capsys: pytest.CaptureFixture[str],
                                                       monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(board, "datetime", Frozen)
    data = write(tmp_path, [row(1)], indexed_through=ago(hours=2), cursor="Y3Vyc29y")
    code, out, err = status(capsys, data)
    assert code == 0
    assert err.splitlines() == [
        "note: the in-progress list is more than an hour old: claims made since may be missing",
        "note: the in-progress list is still being built (a full pass is under way): claims may be missing",
    ]
    assert out.splitlines() == [
        f"Work in progress as of {ago(hours=2)} (in-progress.json is 120 min old), by stage:",
        "  unknown (the in-progress list was written before its stats)",
        "Merge tasks: unknown (the in-progress list was written before merge tasks)",
    ]
