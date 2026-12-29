"""`autoform submission create`, with `gh` and the check programs faked and git real, on a folder standing for github.com
(github_folder), so every fetch and push goes where the remotes' real addresses say."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from autoform_cli import __main__ as cli, github, submissions
from tests.github_folder import git, serve

LAKEFILE = """\
[[lean_lib]]
name = "MathlibExt"
srcDir = "library"
globs = ["MathlibExt.+"]

[[lean_lib]]
name = "MathlibExtTest"
srcDir = "library/tests"
globs = ["MathlibExtTest.+"]
"""
URL = "https://github.com/facebookresearch/atlas-lean/pull/7"
UV = ["uv", "run", "--frozen", "--extra", "dev"]


def _commit(root: Path, files: dict[str, str | None]) -> str:
    """Commit *files*, None deleting one, and give back the new head."""
    for name, text in files.items():
        if text is None:
            (root / name).unlink()
        else:
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text, encoding="utf-8")
    git(root, "add", "-A")
    git(root, "commit", "-q", "-m", "Change.")
    return git(root, "rev-parse", "HEAD")


@pytest.fixture
def author(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> SimpleNamespace:
    """alice's clone, on the branch `topic` of her pull request 7, which her fork (remote `fork`) holds one commit past
    upstream main (remote `origin`). gh describes the pull request (`pr`), its head read from the fork unless `heads`
    gives the next answer to a head read, and records each other call (`gh`). Each check program records how it
    started (`started`) and what its environment holds of a GitHub login (`environments`: the tokens it has, the
    files of its gh configuration folder, and its HOME), and exits with `exits`' status for it (0 by default), or
    raises it, or calls it. Lake, asked to translate a lakefile.lean, which runs it, is recorded alike (`translated`,
    `environments`) where its process would start, and fails to start."""
    hub = serve(tmp_path, monkeypatch, "facebookresearch/atlas-lean", "alice/atlas-lean", "alice/atlas-lean-old")
    git(tmp_path, "init", "-q", "-b", "main", "clone")
    root = Path(git(tmp_path / "clone", "rev-parse", "--show-toplevel"))
    git(root, "remote", "add", "origin", "https://github.com/facebookresearch/atlas-lean.git")
    git(root, "remote", "add", "fork", "git@github.com:alice/atlas-lean.git")
    _commit(root, {"lakefile.toml": LAKEFILE, "library/MathlibExt/Old.lean": "", "README.md": "",
                   "scripts/checks/check_public_references.py": ""})
    git(root, "push", "-q", "origin", "main")
    git(root, "push", "-q", "fork", "main")
    git(root, "switch", "-q", "-c", "topic")
    _commit(root, {"README.md": "Started.\n"})
    git(root, "push", "-q", "fork", "topic")
    monkeypatch.chdir(root)
    fork = hub / "alice/atlas-lean.git"
    state = SimpleNamespace(root=root, fork=fork, views=[], heads=[], gh=[], started=[], environments=[], exits={},
                            translated=[], metadata=None, pr={
        "number": 7, "state": "OPEN", "isDraft": True, "baseRefName": "main", "headRefName": "topic",
        "headRepository": {"name": "atlas-lean"}, "headRepositoryOwner": {"login": "alice"},
        "author": {"login": "alice"}, "title": "Prove A", "body": "Graph: none", "url": URL})
    real_run, real_popen = subprocess.run, subprocess.Popen

    def record(environment: dict[str, str]) -> None:
        state.environments.append((sorted({"GH_TOKEN", "GITHUB_TOKEN"} & set(environment)),
                                   os.listdir(environment["GH_CONFIG_DIR"]), environment.get("HOME")))

    def popen(command: list[str], *args: object, **kwargs: object) -> subprocess.Popen:
        if command[0] == "git":  # as real_run starts it
            return real_popen(command, *args, **kwargs)
        record(kwargs["env"])
        state.translated.append((command[:-1], kwargs["cwd"]))
        raise FileNotFoundError(2, "No such file or directory", command[0])

    def run(command: list[str], *args: object, **kwargs: object) -> subprocess.CompletedProcess:
        if command[0] == "git":
            return real_run(command, *args, **kwargs)
        record(kwargs["env"])
        if "--metadata" in command:  # main's public-reference check, from a temporary copy
            at = command.index("--metadata") + 1
            state.metadata = json.loads(Path(command[at]).read_text(encoding="utf-8"))
            command = [*command[:2], Path(command[2]).name, *command[3:at], "METADATA", *command[at + 1:]]
        return finish(command, kwargs["cwd"])

    def finish(command: list[str], cwd: Path | None) -> subprocess.CompletedProcess:
        state.started.append((command, cwd))
        outcome = state.exits.get(command[0], 0)
        if isinstance(outcome, BaseException):
            raise outcome
        return subprocess.CompletedProcess(command, outcome() if callable(outcome) else outcome)

    def check(args: object) -> int:  # the graph check, which runs in-process
        where = [os.path.relpath(args.blueprint_dir, root), "--lean-root", os.path.relpath(args.lean_root, root)]
        quiet = ["--no-site-warnings"] if args.no_site_warnings else []
        return finish(["autoform", "check", *where, *quiet], None).returncode

    def view(*args: str) -> dict:
        state.views.append(args)
        head = state.heads.pop(0) if args[-1] == "headRefOid" and state.heads else git(fork, "rev-parse", "topic")
        return dict(state.pr, headRefOid=head)

    monkeypatch.setattr(shutil, "which", lambda program: program)  # Lake is installed
    monkeypatch.setattr(subprocess, "Popen", popen)
    monkeypatch.setattr(subprocess, "run", run)
    monkeypatch.setattr(cli, "_check", check)
    monkeypatch.setattr(submissions, "time", SimpleNamespace(sleep=lambda seconds: None))
    monkeypatch.setattr(github, "gh_json", view)
    monkeypatch.setattr(github, "gh", lambda *args, stdin=None: state.gh.append(args) or "")
    monkeypatch.setattr(github, "login", lambda: "alice")
    return state


def _submit(*args: str) -> int:
    return cli.main(["submission", "create", "--remote", "fork", *args])


def _topic(author: SimpleNamespace) -> str:
    return git(author.fork, "rev-parse", "topic")


def _move(author: SimpleNamespace) -> str:
    """Put on the fork's topic a commit made elsewhere, as when the branch moves on GitHub, and give it back."""
    tip = _topic(author)
    moved = git(author.fork, "commit-tree", "-p", tip, "-m", "Elsewhere.", f"{tip}^{{tree}}")
    git(author.fork, "update-ref", "refs/heads/topic", moved)
    return moved


def test_hands_in_a_draft_after_the_checks_of_what_it_changes(author: SimpleNamespace, capsys) -> None:
    main, tip = git(author.root, "rev-parse", "main"), _topic(author)
    head = _commit(author.root, {"library/MathlibExt/New.lean": "", "graph/roadmap/a.md": "", "autoform/a.py": ""})

    assert _submit("--local-checks") == 0

    root = author.root
    assert author.started == [
        (["python3", "-I", "check_public_references.py", "--repo-root", str(root), "--base", main, "--head", head,
          "--metadata", "METADATA", "--public", main, "--public", tip], root),
        (["scripts/check.sh", "preflight"], root),
        (["lake", "build", "MathlibExt.New"], root),
        (["autoform", "check", "graph", "--lean-root", ".", "--no-site-warnings"], None),
        ([*UV, "ruff", "check", "autoform_cli", "tests"], root / "autoform"),
        ([*UV, "pytest", "-q", "-n", "auto"], root / "autoform"),
    ]
    assert author.metadata == {"branch": "topic", "title": "Prove A", "body": "Graph: none"}
    assert author.views == [("pr", "view", "--json", submissions.FIELDS), ("pr", "view", "7", "--json", "headRefOid")]
    assert (_topic(author), author.gh) == (head, [("pr", "ready", "7")])
    out = capsys.readouterr().out
    assert "==> scripts/check.sh preflight\n" in out
    assert out.endswith(
        f"#7 is now ready for review: {URL}\n\n"
        "These checks ran and passed (for the Checks section of the pull request's description):\n"
        "- `python3 scripts/checks/check_public_references.py`\n- `scripts/check.sh preflight`\n"
        "- `lake build MathlibExt.New`\n- `autoform check graph --lean-root . --no-site-warnings`\n"
        "- `cd autoform && uv run --frozen --extra dev ruff check autoform_cli tests`\n"
        "- `cd autoform && uv run --frozen --extra dev pytest -q -n auto`\n")


def test_hands_in_after_the_public_reference_check_alone_by_default(author: SimpleNamespace, capsys) -> None:
    # The branch holds a pre-push hook and a filesystem monitor, and the checkout runs both: neither the status nor the
    # push may start them. Beside lakefile.toml it adds a lakefile.lean, which Lake must not be asked to run.
    for name in ("pre-push", "fsmonitor"):
        program = author.root / "hooks" / name
        program.parent.mkdir(exist_ok=True)
        program.write_text(f"#!/bin/sh\ntouch {author.root.parent / (name + '-ran')}\nexit 1\n", encoding="utf-8")
        program.chmod(0o755)
    git(author.root, "config", "core.hooksPath", "hooks")
    git(author.root, "config", "core.fsmonitor", str(author.root / "hooks" / "fsmonitor"))
    head = _commit(author.root, {"library/MathlibExt/New.lean": "", "graph/roadmap/a.md": "", "autoform/a.py": "",
                                 "lakefile.lean": ""})
    (author.root.parent / "fsmonitor-ran").unlink(missing_ok=True)  # the test's own git ran it: autoform's must not

    assert _submit() == 0

    assert not (author.root.parent / "pre-push-ran").exists()
    assert not (author.root.parent / "fsmonitor-ran").exists()
    assert author.translated == []
    assert [command[0] for command, _ in author.started] == ["python3"]  # main's public-reference check
    assert (_topic(author), author.gh) == (head, [("pr", "ready", "7")])
    assert capsys.readouterr().out.endswith(
        "description):\n- `python3 scripts/checks/check_public_references.py`\n"
        "CI runs the full checks; `autoform submission create --local-checks` runs them here first.\n")


@pytest.mark.parametrize(("files", "focused"), [
    ({"README.md": "Done.\n"}, []),
    ({"library/MathlibExt/Old.lean": "-- changed\n", "library/tests/MathlibExtTest/A/B.lean": ""},
     [["lake", "build", "MathlibExt.Old", "MathlibExtTest.A.B"]]),
    # A removed module, and a Lean file outside the libraries.
    ({"library/MathlibExt/Old.lean": None, "scripts/probe.lean": ""}, []),
    ({"graph/roadmap/a.md": ""}, [["autoform", "check", "graph", "--lean-root", ".", "--no-site-warnings"]]),
    ({"autoform/a.py": ""}, [[*UV, "ruff", "check", "autoform_cli", "tests"], [*UV, "pytest", "-q", "-n", "auto"]]),
])
def test_runs_the_focused_checks_of_what_the_branch_changes(author: SimpleNamespace, capsys, files: dict,
                                                             focused: list) -> None:
    _commit(author.root, files)

    assert _submit("--local-checks") == 0

    assert [command[0] for command, _ in author.started[:2]] == ["python3", "scripts/check.sh"]
    assert [command for command, _ in author.started[2:]] == focused
    no_lake = "no `lake build`: the branch adds or modifies no library Lean module"
    out, err = capsys.readouterr()
    assert (f"note: {no_lake}" in err, f"- {no_lake}" in out) == (not focused or focused[0][0] != "lake",) * 2


def test_a_failing_check_stops_the_push_after_every_check_ran(author: SimpleNamespace, capsys) -> None:
    tip = _topic(author)
    _commit(author.root, {"library/MathlibExt/New.lean": ""})
    author.exits["scripts/check.sh"] = 1

    assert _submit("--local-checks") == 1

    assert [command[0] for command, _ in author.started] == ["python3", "scripts/check.sh", "lake"]
    assert "error: 1 of 3 checks failed (scripts/check.sh preflight), so nothing was pushed" in capsys.readouterr().err
    assert (_topic(author), author.gh) == (tip, [])


def test_a_missing_lake_fails_its_check(author: SimpleNamespace, capsys) -> None:
    tip = _topic(author)
    _commit(author.root, {"library/MathlibExt/New.lean": ""})
    author.exits["lake"] = FileNotFoundError(2, "No such file or directory", "lake")

    assert _submit("--local-checks") == 1

    err = capsys.readouterr().err
    assert "error: `lake build MathlibExt.New` could not start (No such file or directory)" in err
    assert "1 of 3 checks failed (lake build MathlibExt.New)" in err
    assert (_topic(author), author.gh) == (tip, [])


def test_an_already_ready_pull_request_is_pushed_and_left_ready(author: SimpleNamespace, capsys) -> None:
    author.pr["isDraft"] = False
    head = _commit(author.root, {"README.md": "Done.\n"})

    assert _submit("--pr", "7") == 0

    assert author.views == [("pr", "view", "7", "--json", submissions.FIELDS),
                            ("pr", "view", "7", "--json", "headRefOid")]
    assert (_topic(author), author.gh) == (head, [])
    assert f"#7 was already ready for review: {URL}\n" in capsys.readouterr().out


@pytest.mark.parametrize(("change", "message"), [
    ({"state": "CLOSED"}, "#7 is closed: only an open pull request is handed in"),
    ({"state": "MERGED"}, "#7 is merged: only an open pull request is handed in"),
    ({"baseRefName": "graph-batch"}, "#7 is based on graph-batch, not main"),
    ({"author": {"login": "bob"}}, "#7 is bob's, and gh is logged in as alice"),
    ({"headRepository": None}, "gh pr view did not describe the pull request and its head repository"),
    ({"headRepository": {"name": "atlas-lean-old"}},
     "--remote fork does not push to alice/atlas-lean-old, the repository of #7's branch"),
])
def test_refuses_a_pull_request_it_cannot_hand_in(author: SimpleNamespace, capsys, change: dict,
                                                   message: str) -> None:
    tip = _topic(author)
    _commit(author.root, {"README.md": "Done.\n"})
    author.pr.update(change)

    assert _submit() == 1

    assert f"error: {message}" in capsys.readouterr().err
    assert (author.started, author.gh, _topic(author)) == ([], [], tip)


@pytest.mark.parametrize(("remote", "push_url"), [
    ("origin", None),  # upstream, not the fork
    ("fork", "git@github.com:alice/atlas-lean-old.git"),  # fetches from the fork, pushes elsewhere
    ("fork", "https://github.com/alice/atlas-lean-old"),
    ("local", None),  # the fork by its path: not a GitHub address
])
def test_refuses_a_remote_that_does_not_push_to_the_head_repository(author: SimpleNamespace, capsys, remote: str,
                                                                     push_url: str | None) -> None:
    tip = _topic(author)
    _commit(author.root, {"README.md": "Done.\n"})
    if remote == "local":
        git(author.root, "remote", "add", "local", str(author.fork))
    if push_url:
        git(author.root, "remote", "set-url", "--push", remote, push_url)

    assert cli.main(["submission", "create", "--remote", remote]) == 1

    assert (f"error: --remote {remote} does not push to alice/atlas-lean, the repository of #7's branch"
            in capsys.readouterr().err)
    old = git(author.fork.parent / "atlas-lean-old.git", "for-each-ref", "refs/heads")
    assert (author.started, author.gh, _topic(author), old) == ([], [], tip, "")


@pytest.mark.parametrize("path", ["README.md", "notes.txt"])
def test_refuses_a_worktree_with_uncommitted_changes(author: SimpleNamespace, capsys, path: str) -> None:
    (author.root / path).write_text("Not committed.\n", encoding="utf-8")

    assert _submit() == 1

    assert "the worktree has uncommitted changes or untracked files" in capsys.readouterr().err
    assert (author.started, author.gh) == ([], [])


def test_refuses_before_the_checks_when_the_pushed_branch_has_commits_head_lacks(author: SimpleNamespace,
                                                                                 capsys) -> None:
    _commit(author.root, {"README.md": "Done.\n"})
    moved = _move(author)

    assert _submit() == 1

    assert "error: topic on fork has commits that HEAD lacks: integrate them first" in capsys.readouterr().err
    assert (author.started, author.gh, _topic(author)) == ([], [], moved)


def test_a_push_refused_because_the_branch_moved_meanwhile_asks_to_integrate_first(author: SimpleNamespace,
                                                                                   capsys) -> None:
    _commit(author.root, {"README.md": "Done.\n"})
    moved = []
    author.exits["python3"] = lambda: moved.append(_move(author)) or 0

    assert _submit() == 1

    assert "error: topic on fork has commits that HEAD lacks: integrate them first" in capsys.readouterr().err
    assert (author.gh, _topic(author)) == ([], moved[0])


@pytest.mark.parametrize("leave", [
    lambda root: _commit(root, {"autoform/a.py": "x = 2\n"}),  # another commit
    lambda root: (root / "autoform/a.py").write_text("x = 3\n", encoding="utf-8"),  # another tracked file's content
])
def test_the_checks_stop_once_the_worktree_leaves_the_commit_checked(author: SimpleNamespace, capsys, leave) -> None:
    tip = _topic(author)
    _commit(author.root, {"autoform/a.py": "x = 1\n"})
    author.exits["scripts/check.sh"] = lambda: leave(author.root) and 0

    assert _submit("--local-checks") == 1

    err = capsys.readouterr().err
    assert "error: the worktree left the commit to hand in during the checks, so nothing more ran" in err
    # No check ran after the change: uv, which would have run autoform's tests on the new code, never started.
    assert [command[0] for command, _ in author.started] == ["python3", "scripts/check.sh"]
    assert (author.gh, _topic(author)) == ([], tip)


@pytest.mark.parametrize(("heads", "ready"), [
    (["0" * 40], True),  # GitHub shows the push a moment late
    (["f" * 40] * submissions.HEAD_READS, False),  # or keeps showing another head
])
def test_marks_ready_only_once_github_shows_the_checked_commit(author: SimpleNamespace, capsys, heads: list[str],
                                                               ready: bool) -> None:
    head = _commit(author.root, {"README.md": "Done.\n"})
    author.heads = list(heads)

    assert _submit() == (0 if ready else 1)

    assert _topic(author) == head
    assert author.gh == ([("pr", "ready", "7")] if ready else [])
    if not ready:
        assert (f"error: GitHub shows #7's head at {'f' * 40}, not at the commit checked and pushed, {head}, so it was "
                "not marked ready") in capsys.readouterr().err


def test_the_checks_run_without_your_github_login(author: SimpleNamespace, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GH_TOKEN", "a token")
    monkeypatch.setenv("GITHUB_TOKEN", "a token")
    _commit(author.root, {"library/MathlibExt/New.lean": "", "autoform/a.py": ""})

    assert _submit("--local-checks") == 0

    # The public-reference check, check.sh, lake, ruff and pytest: no token, an empty gh configuration, HOME kept.
    assert author.environments == [([], [], os.environ["HOME"])] * 5


@pytest.mark.parametrize("toml", [LAKEFILE, None], ids=["beside-lakefile.toml", "alone"])
def test_lake_translates_a_lakefile_lean_without_your_github_login(
    author: SimpleNamespace, monkeypatch: pytest.MonkeyPatch, capsys, tmp_path: Path, toml: str | None
) -> None:
    (tmp_path / "gh").mkdir()
    (tmp_path / "gh/hosts.yml").write_text("github.com:\n", encoding="utf-8")
    monkeypatch.setenv("GH_CONFIG_DIR", str(tmp_path / "gh"))
    monkeypatch.setenv("GH_TOKEN", "a token")
    monkeypatch.setenv("GITHUB_TOKEN", "a token")
    tip = _topic(author)
    _commit(author.root, {"lakefile.toml": toml, "lakefile.lean": "", "library/MathlibExt/New.lean": ""})

    assert _submit("--local-checks") == 1

    assert author.translated == [(["lake", "translate-config", "toml"], str(author.root))]
    assert author.environments == [([], [], os.environ["HOME"])]
    assert "error: lake translate-config failed: " in capsys.readouterr().err
    assert (author.started, author.gh, _topic(author)) == ([], [], tip)


@pytest.mark.parametrize("leave", [
    lambda root: _commit(root, {"lakefile.lean": "-- another commit's\n"}),
    lambda root: (root / "lakefile.lean").write_text("-- not committed\n", encoding="utf-8"),
])
def test_lake_translates_no_lakefile_lean_once_the_worktree_leaves_the_commit_checked(
    author: SimpleNamespace, monkeypatch: pytest.MonkeyPatch, capsys, leave
) -> None:
    tip = _topic(author)
    _commit(author.root, {"lakefile.lean": "", "library/MathlibExt/New.lean": ""})
    changed_paths = submissions.changed_paths
    monkeypatch.setattr(submissions, "changed_paths", lambda *args: (changed_paths(*args), leave(author.root))[0])

    assert _submit("--local-checks") == 1

    assert "error: the worktree left the commit to hand in during the checks" in capsys.readouterr().err
    assert (author.translated, author.started, author.gh, _topic(author)) == ([], [], [], tip)
