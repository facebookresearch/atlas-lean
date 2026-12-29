"""`autoform merge`: merge tasks, for maintainers (docs/infra/merging.md#merge-tasks).

gh is faked and the in-progress list given; git is real, on a folder standing for github.com (github_folder), whose
upstream main holds a merge-areas file and stand-ins for main's scripts/landing/merge_areas.py and preflight.py, so that
the tests read nothing outside autoform/. Nothing reaches the network.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from autoform_cli import __main__ as cli, github, merges, picker
from autoform_cli.picker import Failure
from tests.github_folder import git, serve
from tests.in_progress_fixture import NOW, Frozen

# Stands in for main's merge_areas.py, as the merge commands rely on it: AREA... -- reads paths on its input, prints each
# one outside the areas with its area after a tab, and exits 1 when there is one, 0 when none. A path lies in the area
# with a folder that starts it, else in other.
MERGE_AREAS = """import json, sys
held = sys.argv[1:sys.argv.index("--")]
areas = json.load(open(".github/merge-areas.json"))["areas"]
outside = []
for path in sys.stdin.read().split():
    area = next((name for name, folders in areas.items() if path.startswith(tuple(folders))), "other")
    if area not in held:
        outside.append(path + "\\t" + area)
print("\\n".join(outside))
sys.exit(1 if outside else 0)
"""
# Stands in for main's preflight.py: it shows that it runs isolated and what it was asked, and exits with the status
# that VERDICTS gives its pull request.
PREFLIGHT = """import json, os, sys
print("preflight", "isolated" if sys.flags.isolated else "not isolated", *sys.argv[1:])
sys.exit(json.loads(os.environ["VERDICTS"])[sys.argv[1]])
"""
AREAS = {"schema": "atlas-merge-areas/v1", "areas": {"lean": ["library/"], "graph": ["graph/"]}}


class Gh:
    """gh, faked: a call's answer is answers[its first two arguments], a text or a function of its arguments; a
    Failure answer is raised. calls keeps every call."""

    def __init__(self) -> None:
        self.answers: dict = {("api", "user"): "adam\n"}
        self.calls: list[tuple[str, ...]] = []

    def __call__(self, *arguments: str, stdin: str | None = None) -> str:
        self.calls.append(arguments)
        answer = self.answers[arguments[:2]]
        answer = answer(*arguments) if callable(answer) else answer
        if isinstance(answer, Failure):
            raise answer
        return answer


@pytest.fixture
def gh(monkeypatch: pytest.MonkeyPatch) -> Gh:
    fake = Gh()
    monkeypatch.setattr(github, "gh", fake)
    return fake


@pytest.fixture
def main(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """A clean checkout of upstream main, where the commands run."""
    serve(tmp_path, monkeypatch, "facebookresearch/atlas-lean")
    source = tmp_path / "source"
    (source / ".github").mkdir(parents=True)
    (source / ".github" / "merge-areas.json").write_text(json.dumps(AREAS), encoding="utf-8")
    (source / "scripts" / "landing").mkdir(parents=True)
    (source / "scripts" / "landing" / "merge_areas.py").write_text(MERGE_AREAS, encoding="utf-8")
    (source / "scripts" / "landing" / "preflight.py").write_text(PREFLIGHT, encoding="utf-8")
    git(tmp_path, "init", "-q", "-b", "main", str(source))
    git(source, "add", "-A")
    git(source, "commit", "-q", "-m", "main")
    git(source, "push", "-q", f"{github.UPSTREAM}.git", "main")
    git(tmp_path, "clone", "-q", f"{github.UPSTREAM}.git", "main")
    monkeypatch.chdir(tmp_path / "main")
    return tmp_path / "main"


def progress(*rows: tuple[int, str, str]) -> dict:
    """An in-progress list of rows (number, stage, since), with lean held by #20 since then."""
    return {"indexed_through": "2999-01-01T00:00:00Z",
            "merge_tasks": {"lean": {"pr": 20, "author": "adam", "since": "2999-01-01T00:00:00Z"}, "graph": None},
            "rows": [{"pr": number, "stage": stage, "since": since} for number, stage, since in rows]}


def test_acquire_pushes_an_empty_commit_on_main_and_opens_a_draft_from_it(
    main: Path, gh: Gh, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(merges, "datetime", Frozen)
    gh.answers[("pr", "create")] = "https://github.com/facebookresearch/atlas-lean/pull/42\n"
    upstream = main.parent / "github.com/facebookresearch/atlas-lean.git"
    head, tree = git(main, "rev-parse", "HEAD"), git(main, "rev-parse", "HEAD^{tree}")
    branch = f"merge/lean+graph/adam-{NOW:%Y%m%dT%H%M%SZ}"

    assert cli.main(["merge", "acquire", "--areas", "lean,graph,lean"]) == 0
    assert git(upstream, "for-each-ref", "--format=%(refname:short)", "refs/heads/merge") == branch
    assert git(upstream, "log", "--format=%T %P %s", "-1", branch) == f"{tree} {head} Merge task"
    assert gh.calls == [("api", "user", "--jq", ".login"),
                        ("pr", "create", "--draft", "--base", "main", "--head", branch, "--title",
                         "Merge task: lean graph", "--body", "docs/infra/merging.md#merge-tasks")]
    out = capsys.readouterr().out
    assert f"Opened merge task #42 from {branch}: https://github.com/facebookresearch/atlas-lean/pull/42" in out
    assert "preflight decides" in out

    # The push is never forced: the same branch, opened again in the same second once main has moved on, keeps its
    # commit, and no pull request is opened.
    first = git(upstream, "rev-parse", branch)
    git(main, "commit", "-q", "--allow-empty", "-m", "main moves on")
    git(main, "push", "-q", "origin", "HEAD:main")
    gh.calls.clear()
    assert cli.main(["merge", "acquire", "--areas", "lean,graph"]) == 1
    assert "error: git push:" in capsys.readouterr().err
    assert git(upstream, "rev-parse", branch) == first
    assert gh.calls == [("api", "user", "--jq", ".login")]
    # A pull request gh fails to open leaves the pushed branch, and the error says so.
    gh.answers[("pr", "create")] = Failure("gh pr create: HTTP 502")
    assert cli.main(["merge", "acquire", "--areas", "other"]) == 1
    assert (f"error: gh pr create: HTTP 502 (merge/other/adam-{NOW:%Y%m%dT%H%M%SZ} is pushed, with no pull request)"
            in capsys.readouterr().err)


def test_the_commands_that_read_main_refuse_another_checkout_or_area(
    main: Path, gh: Gh, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    upstream = main.parent / "github.com/facebookresearch/atlas-lean.git"
    monkeypatch.setattr(picker, "load_data", lambda source: pytest.fail("the checkout is checked first"))
    assert cli.main(["merge", "acquire", "--areas", "lean,docs"]) == 1
    assert "names no area docs; it names graph, lean, other" in capsys.readouterr().err
    (main / "notes.txt").write_text("untracked files do not count\n", encoding="utf-8")
    (main / ".github" / "merge-areas.json").write_text(json.dumps({"areas": {"docs": ["docs/"]}}), encoding="utf-8")
    for command in (["acquire", "--areas", "docs"], ["batch-ready", "--areas", "docs"],
                    ["enqueue", "5", "--merge-task", "4"], ["release", "4"]):
        assert cli.main(["merge", *command]) == 1
        assert "this checkout of main has changes" in capsys.readouterr().err
    git(main, "commit", "-q", "-am", "a local change")
    assert cli.main(["merge", "acquire", "--areas", "docs"]) == 1
    assert "HEAD is not upstream main (" in capsys.readouterr().err
    assert not git(upstream, "for-each-ref", "refs/heads/merge") and gh.calls == []
    for wrong in (["--areas", "Lean"], ["--areas", "lean,"]):
        with pytest.raises(SystemExit) as usage:
            cli.main(["merge", "acquire", *wrong])
        assert usage.value.code == 2


def test_batch_ready_lists_the_longest_waiting_first_and_with_areas_those_inside(
    main: Path, gh: Gh, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    listed = progress((5, "ready-to-merge", "2026-12-18T10:00:00Z"), (6, "ready-to-merge", "2026-12-18T09:00:00Z"),
                      (7, "ready-to-merge", "2026-12-18T11:00:00Z"), (8, "awaiting-review", "2026-12-18T08:00:00Z"),
                      (9, "ready-to-merge", "2026-12-18T12:00:00Z"))
    monkeypatch.setattr(picker, "load_data", lambda source: ({}, listed))
    assert cli.main(["merge", "batch-ready"]) == 0
    assert capsys.readouterr().out == "6\n5\n7\n9\n"

    diffs = {"5": "library/A.lean\ngraph/a.md\nscripts/b.py\n", "6": "library/B.lean\n", "7": "",
             "9": Failure("gh pr diff: HTTP 406: too large")}
    gh.answers[("pr", "diff")] = lambda *arguments: diffs[arguments[2]]
    assert cli.main(["merge", "batch-ready", "--areas", "lean", "--json"]) == 0
    out, err = capsys.readouterr()
    # An empty diff lies in every area; a pull request whose paths gh cannot list is left out, with a note.
    assert json.loads(out)["ready"] == [6, 7] and json.loads(out)["merge_tasks"]["lean"]["pr"] == 20
    assert "note: #5 left out: it changes paths in graph, other too" in err
    assert "note: #9 left out: gh pr diff: HTTP 406: too large" in err
    assert gh.calls[-1] == ("pr", "diff", "9", "--name-only")
    assert cli.main(["merge", "batch-ready", "--areas", "lean,graph,other"]) == 0
    assert capsys.readouterr().out == "6\n5\n7\n"
    assert cli.main(["merge", "batch-ready", "--areas", "docs"]) == 1
    assert "names no area docs" in capsys.readouterr().err

    assert cli.main(["merge", "list"]) == 0
    assert "  lean: #20 by adam since 2999-01-01T00:00:00Z" in capsys.readouterr().out


def test_enqueue_runs_mains_preflight_on_each_in_order_and_stops_without_a_verdict(
    main: Path, capfd, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("VERDICTS", json.dumps({"5": 0, "6": 1, "7": 2, "8": 0}))
    assert cli.main(["merge", "enqueue", "5", "6", "7", "8", "--merge-task", "42"]) == 1
    out, err = capfd.readouterr()
    assert out.splitlines() == ["preflight isolated 5 --merge-task 42 --enqueue",
                                "preflight isolated 6 --merge-task 42 --enqueue",
                                "preflight isolated 7 --merge-task 42 --enqueue",
                                "Queued: #5",
                                "Not queued (NOT READY or refused; preflight says why above): #6"]
    assert err == "error: preflight gave no verdict on #7 (exit status 2); not checked: #7 #8\n"

    assert cli.main(["merge", "enqueue", "8", "5", "--merge-task", "42"]) == 0
    assert capfd.readouterr().out.splitlines()[-1] == "Queued: #8 #5"


def test_release_closes_only_your_own_open_merge_task(main: Path, gh: Gh, capsys) -> None:
    """A merge task's branch as main's merge_areas.py reads one: merge/<area>[+<area>...]/<suffix>, each area named in
    main's .github/merge-areas.json."""
    task = {"state": "OPEN", "author": {"login": "Adam"}, "headRefName": "merge/lean+other/adam-1"}
    gh.answers[("pr", "view")] = lambda *arguments: json.dumps(task)
    gh.answers[("pr", "close")] = ""
    for change, error in (
        ({"headRefName": "merge/fix"}, "#42 is not a merge task: its branch merge/fix is not merge/<area>"),
        ({"headRefName": "merge/docs/adam-1"},
         "#42 is not a merge task: main's .github/merge-areas.json names no area docs"),
        ({"author": {"login": "eve"}}, "#42 is eve's merge task, not yours (adam)"),
        ({"state": "CLOSED"}, "merge task #42 is closed already"),
    ):
        task.update(change)
        assert cli.main(["merge", "release", "42"]) == 1
        assert error in capsys.readouterr().err
        task.update({"state": "OPEN", "author": {"login": "Adam"}, "headRefName": "merge/lean+other/adam-1"})
    assert ("pr", "close", "42") not in gh.calls
    assert cli.main(["merge", "release", "42"]) == 0
    assert gh.calls[-1] == ("pr", "close", "42")
    assert "Closed merge task #42: it holds nothing now" in capsys.readouterr().out
