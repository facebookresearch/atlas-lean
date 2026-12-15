"""A pull request's compile job may start from the build of main's push run: the verify workflow looks the run up
by its metadata, fetches its `lake pack` archive, restores it, lets Lake reuse what its traces match, and removes
the modules this build did not fetch, so the audit reads the modules a build from scratch has. Pushes, and anything
that can't be reused that way, build from scratch.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import random
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path
from types import ModuleType

import pytest

from autoform_cli.scaffold import scaffold_project
from tests.audit_fixture import _load_helper, _run, _write
from tests.test_lake_artifact_audit import _REAL_LEAN, _TOOLCHAIN, _metadata

yaml = pytest.importorskip("yaml")

_BASH = shutil.which("bash")
_JQ = shutil.which("jq")


@pytest.fixture
def helper(repo_root: Path) -> ModuleType:
    return _load_helper(repo_root)


@pytest.fixture(scope="module")
def workflow(tmp_path_factory: pytest.TempPathFactory) -> dict:
    project = tmp_path_factory.mktemp("scaffolded")
    scaffold_project(project, title="Reuse", autoform_ref="1" * 40)
    return yaml.safe_load((project / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8"))


def _steps(workflow: dict) -> dict[str, dict]:
    return {step["name"]: step for step in workflow["jobs"]["compile"]["steps"]}


def _lake_hash(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()[:16]


#: The parts of a module-system module's .olean, in the order its trace lists them.
_MODULE_PARTS = (".olean", ".olean.server", ".olean.private")


def _module_files(
    module: str, content: bytes, *, path: str | None = None, parts: tuple[str, ...] = (".olean",)
) -> dict[str, bytes]:
    """A module's files in a Lake build directory, with the trace naming its artifacts' hashes."""

    path = module.replace(".", "/") if path is None else path
    stem = "lib/lean/" + path
    ilean = _metadata(module)
    oleans = {part: content if part == ".olean" else content + part.encode() for part in parts}
    trace = {
        "synthetic": False,
        "depHash": "0" * 16,
        "inputs": [["Module.name: " + module, "x"], ["Package.id?: (some Root)", "x"]],
        "outputs": {
            "m": False,
            "o": [_lake_hash(data) + part for part, data in oleans.items()],
            "i": f"{_lake_hash(ilean)}.ilean",
            "c": "x.c",
        },
    }
    files = {stem + part: data for part, data in oleans.items()}
    files.update({stem + part + ".hash": _lake_hash(data).encode() for part, data in oleans.items()})
    return {
        **files,
        f"{stem}.ilean": ilean,
        f"{stem}.trace": json.dumps(trace).encode(),
        f"{stem}.ilean.hash": _lake_hash(ilean).encode(),
        "ir/" + path + ".c": b"/* c */",
        "ir/" + path + ".c.hash": b"0123456789abcdef",
    }


def _tgz(
    path: Path, files: dict[str, bytes], *, extra: list[tarfile.TarInfo] = (), modes: dict[str, int] | None = None
) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tarfile.open(path, "w:gz") as packed:
        for name, content in files.items():
            info = tarfile.TarInfo("./" + name)
            info.size, info.mode = len(content), (modes or {}).get(name, 0o644)
            packed.addfile(info, io.BytesIO(content))
        for info in extra:
            packed.addfile(info)
    return path


def _mark(build: Path, module: str, *, path: str | None = None) -> None:
    """What Lake leaves beside a module it fetched: a .hash file of each artifact, from the bytes on disk."""

    stem = build / "lib/lean" / (module.replace(".", "/") if path is None else path)
    for suffix in (*_MODULE_PARTS, ".ilean"):
        artifact = stem.with_name(stem.name + suffix)
        if artifact.is_file():
            artifact.with_name(artifact.name + ".hash").write_text(_lake_hash(artifact.read_bytes()), encoding="utf-8")


# The helper's two modes.


def test_restoring_writes_every_file_but_lakes_hash_files_and_plants_the_canary(
    helper: ModuleType, tmp_path: Path
) -> None:
    files = {**_module_files("Root", b"root"), **_module_files("Root.Old", b"old")}
    archive = _tgz(tmp_path / "main.tgz", files)
    build = tmp_path / ".lake/build"

    count = helper.restore_build(archive, build)

    written = sorted(str(path.relative_to(build)) for path in build.rglob("*") if path.is_file())
    kept = sorted(name for name in files if not name.endswith(".hash"))
    canary = ["lib/lean/autoform-reuse-canary.ilean", "lib/lean/autoform-reuse-canary.olean"]
    assert count == len(kept) and written == sorted(kept + canary)
    assert (build / "lib/lean/Root/Old.olean").read_bytes() == b"old"


@pytest.mark.parametrize(
    ("member", "refusal"),
    [
        (tarfile.TarInfo("./lib/lean/link.olean"), "not a regular file"),
        (tarfile.TarInfo("/etc/passwd"), "unsafe"),
        (tarfile.TarInfo("./lib/../../escape.olean"), "unsafe"),
        (tarfile.TarInfo("./lib/lean/Root.olean"), "duplicate"),
    ],
    ids=["symlink", "absolute", "parent", "duplicate"],
)
def test_restoring_refuses_a_member_that_is_not_a_plain_file_at_a_safe_path(
    helper: ModuleType, tmp_path: Path, member: tarfile.TarInfo, refusal: str
) -> None:
    if member.name.endswith("link.olean"):
        member.type, member.linkname = tarfile.SYMTYPE, "/etc/passwd"
    archive = _tgz(tmp_path / "main.tgz", _module_files("Root", b"root"), extra=[member])

    with pytest.raises(helper.AuditInputError, match=refusal):
        helper.restore_build(archive, tmp_path / ".lake/build")
    assert not (tmp_path / ".lake/escape.olean").exists()  # where the parent member would land


def test_restoring_keeps_execute_bits(helper: ModuleType, tmp_path: Path) -> None:
    files = {**_module_files("Root", b"root"), "bin/tool": b"#!/bin/sh\n"}
    build = tmp_path / ".lake/build"

    helper.restore_build(_tgz(tmp_path / "main.tgz", files, modes={"bin/tool": 0o755}), build)

    assert os.access(build / "bin/tool", os.X_OK)
    assert not os.access(build / "lib/lean/Root.olean", os.X_OK)


def test_restoring_refuses_an_archive_cut_short(helper: ModuleType, tmp_path: Path) -> None:
    archive = _tgz(tmp_path / "main.tgz", _module_files("Root", random.Random(0).randbytes(300_000)))
    # Cut inside the first member's bytes, after its header.
    archive.write_bytes(archive.read_bytes()[: archive.stat().st_size // 2])

    with pytest.raises(helper.AuditInputError, match="cannot read main's build archive"):
        helper.restore_build(archive, tmp_path / ".lake/build")


def test_restoring_refuses_a_build_directory_that_exists(helper: ModuleType, tmp_path: Path) -> None:
    (tmp_path / ".lake/build").mkdir(parents=True)

    with pytest.raises(FileExistsError):
        helper.restore_build(_tgz(tmp_path / "main.tgz", _module_files("Root", b"root")), tmp_path / ".lake/build")


def _restored(helper: ModuleType, tmp_path: Path, *modules: str, parts: tuple[str, ...] = (".olean",)) -> Path:
    files: dict[str, bytes] = {}
    for module in modules:
        files.update(_module_files(module, module.encode(), parts=parts))
    build = tmp_path / ".lake/build"
    helper.restore_build(_tgz(tmp_path / "main.tgz", files), build)
    return build


def test_pruning_removes_each_module_this_build_did_not_fetch(helper: ModuleType, tmp_path: Path) -> None:
    build = _restored(helper, tmp_path, "Root", "Root.Old", "Root.Old.Sub")
    for module in ("Root", "Root.Old.Sub"):
        _mark(build, module)

    removed = helper.prune_build(build)

    assert removed == ("lib/lean/Root/Old",)
    library = sorted(path.name for path in (build / "lib/lean/Root").iterdir())
    assert library == ["Old"]  # the directory of Root.Old.Sub stays
    assert sorted(path.name for path in (build / "ir/Root").iterdir()) == ["Old"]
    assert (build / "lib/lean/Root/Old/Sub.olean").exists() and (build / "lib/lean/Root.olean.hash").exists()
    assert not (build / "lib/lean/autoform-reuse-canary.olean").exists()


def test_pruning_spares_a_directory_named_like_a_removed_module(helper: ModuleType, tmp_path: Path) -> None:
    # «Root.Old».Sub lives in lib/lean/Root.Old/, beside the files of a removed Root.Old.
    files = {
        **_module_files("Root", b"Root"),
        **_module_files("«Root.Old»", b"stale", path="Root.Old"),
        **_module_files("«Root.Old».Sub", b"kept", path="Root.Old/Sub"),
    }
    build = tmp_path / ".lake/build"
    helper.restore_build(_tgz(tmp_path / "main.tgz", files), build)
    _mark(build, "Root")
    _mark(build, "«Root.Old».Sub", path="Root.Old/Sub")

    assert helper.prune_build(build) == ("lib/lean/Root.Old",)
    assert (build / "lib/lean/Root.Old/Sub.olean").read_bytes() == b"kept"
    assert not (build / "lib/lean/Root.Old.olean").exists()


def test_pruning_keeps_a_module_whose_every_olean_part_matches_its_trace(helper: ModuleType, tmp_path: Path) -> None:
    build = _restored(helper, tmp_path, "Root", parts=_MODULE_PARTS)
    _mark(build, "Root")

    assert helper.prune_build(build) == ()
    assert (build / "lib/lean/Root.olean.private").read_bytes() == b"Root.olean.private"


@pytest.mark.parametrize(
    ("damage", "refusal"),
    [
        ("canary", "no module owns"),
        ("half", "only one of"),
        ("synthetic", "no build wrote"),
        ("no-synthetic", "no build wrote"),
        (".olean", r"bytes of Root\.olean differ"),
        (".olean.server", r"bytes of Root\.olean\.server differ"),
        (".olean.private", r"bytes of Root\.olean\.private differ"),
        (".ilean", r"bytes of Root\.ilean differ"),
        ("missing-part", "other .olean files than it has"),
        ("undescribed-part", "other .olean files than it has"),
        ("no-trace", "cannot read the Lake trace"),
        ("no-outputs", "no build wrote"),
    ],
)
def test_pruning_refuses_marks_it_cannot_trust(helper: ModuleType, tmp_path: Path, damage: str, refusal: str) -> None:
    build = _restored(helper, tmp_path, "Root", parts=_MODULE_PARTS)
    _mark(build, "Root")
    root = build / "lib/lean/Root"
    trace_path = Path(f"{root}.trace")
    trace = json.loads(trace_path.read_text(encoding="utf-8"))
    if damage == "canary":
        (build / "lib/lean/autoform-reuse-canary.olean.hash").write_text("0" * 16, encoding="utf-8")
    elif damage == "half":
        Path(f"{root}.ilean.hash").unlink()
    elif damage == "synthetic":
        trace_path.write_text(json.dumps({**trace, "synthetic": True}), encoding="utf-8")
    elif damage == "no-synthetic":
        del trace["synthetic"]
        trace_path.write_text(json.dumps(trace), encoding="utf-8")
    elif damage.startswith("."):
        Path(f"{root}{damage}").write_bytes(b"damaged")
        _mark(build, "Root")
    elif damage == "missing-part":
        for extra in ("", ".hash"):
            Path(f"{root}.olean.private{extra}").unlink()
    elif damage == "undescribed-part":
        outputs = {**trace["outputs"], "o": trace["outputs"]["o"][:2]}
        trace_path.write_text(json.dumps({**trace, "outputs": outputs}), encoding="utf-8")
    elif damage == "no-trace":
        trace_path.unlink()
    else:
        del trace["outputs"]
        trace_path.write_text(json.dumps(trace), encoding="utf-8")

    with pytest.raises(helper.ReuseRefused, match=refusal):
        helper.prune_build(build)


def test_the_helper_reports_a_refusal_as_exit_status_1(helper: ModuleType, tmp_path: Path, capsys) -> None:
    build = _restored(helper, tmp_path, "Root")
    (build / "lib/lean/autoform-reuse-canary.ilean.hash").write_text("0" * 16, encoding="utf-8")

    assert helper.main(["--prune-build", str(build)]) == 1
    assert "Lake marked files no module owns" in capsys.readouterr().err
    assert helper.main(["--restore-build", str(tmp_path / "missing.tgz"), str(tmp_path / "other")]) == 1


# The workflow's steps.


def test_only_a_pull_request_looks_for_and_fetches_mains_build(workflow: dict) -> None:
    steps = _steps(workflow)
    names = list(steps)

    assert names.index("Look for main's build") < names.index("Fetch main's build") < names.index("Build Lean")
    assert steps["Look for main's build"]["if"] == "github.event_name == 'pull_request'"
    assert steps["Look for main's build"]["id"] == "main-build"
    assert steps["Look for main's build"]["env"] == {
        "GH_TOKEN": "${{ github.token }}",
        "BASE_SHA": "${{ github.event.pull_request.base.sha }}",
    }
    assert steps["Fetch main's build"]["if"] == "steps.main-build.outputs.run-id != ''"
    assert steps["Fetch main's build"]["id"] == "main-build-fetch"
    for name in ("Look for main's build", "Fetch main's build"):
        assert steps[name]["continue-on-error"] is True
    fetch = steps["Fetch main's build"]
    assert fetch["uses"].startswith("actions/download-artifact@")
    upload = steps["Hand the build to the audit job"]["with"]
    assert fetch["with"]["name"] == upload["name"] == "autoform-root-build"
    assert fetch["with"]["run-id"] == "${{ steps.main-build.outputs.run-id }}"
    # Build Lean reads the archive where the fetch puts the file the push run uploaded.
    fetched = fetch["with"]["path"].replace("${{ runner.temp }}", "${RUNNER_TEMP:-/tmp}")
    uploaded = upload["path"].rsplit("/", 1)[-1]
    assert f'main_build="{fetched}/{uploaded}"' in steps["Build Lean"]["run"]
    assert steps["Build Lean"]["env"]["MAIN_BUILD_LOOKUP"] == "${{ steps.main-build.outcome }}"
    assert steps["Build Lean"]["env"]["MAIN_BUILD_FETCHED"] == "${{ steps.main-build-fetch.outcome }}"
    assert workflow["permissions"] == {"contents": "read"}
    assert workflow["jobs"]["compile"]["permissions"] == {"contents": "read", "actions": "read"}
    # The audit job reads Actions only for main's replay record (#854).
    assert workflow["jobs"]["audit"]["permissions"] == {"contents": "read", "actions": "read"}
    retention = "${{ github.event_name == 'push' && !github.event.repository.private && 7 || 1 }}"
    assert upload["retention-days"] == retention


def _bash(script: str, cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess[str]:
    path = cwd.parent / f"{cwd.name}-step.sh"
    path.write_text(script, encoding="utf-8")
    return subprocess.run([_BASH, "-e", str(path)], cwd=cwd, env=env, capture_output=True, text=True, timeout=120)


_REPO = "owner/project"
_WORKFLOW_PATH = ".github/workflows/autoform-verify.yml"

# GitHub's API, answered from STUB_FIXTURES, with jq run as gh runs it for --jq.
_STUB_GH = f"""#!{sys.executable}
import json, os, subprocess, sys
arguments = sys.argv[1:]
with open(os.environ["STUB_LOG"], "a") as log:
    log.write(json.dumps(arguments) + "\\n")
path = next(argument for argument in arguments if argument.startswith("repos/"))
endpoint, _, query = path.removeprefix("repos/{_REPO}/").partition("?")
fields = [arguments[i + 1] for i, argument in enumerate(arguments) if argument in ("-f", "-F")]
if endpoint == "actions/workflows/autoform-verify.yml/runs":
    # Without -X GET, gh sends the fields as a POST body.
    assert arguments[arguments.index("-X") + 1] == "GET", arguments
    # Exactly these filters: one on the run's status or conclusion would drop runs whose audit failed.
    assert sorted(fields) == ["branch=main", "event=push", "per_page=30"], fields
    name = "runs"
elif endpoint == "activity":
    assert sorted(query.split("&")) == ["per_page=100", "ref=refs/heads/main"], query
    name = "activity"
else:
    actions, runs, run, kind = endpoint.split("/")
    assert (actions, runs) == ("actions", "runs"), path
    name = f"{{kind}}-{{run}}"
data = open(os.path.join(os.environ["STUB_FIXTURES"], name + ".json")).read()
if "--jq" in arguments:
    expression = arguments[arguments.index("--jq") + 1]
    sys.exit(subprocess.run(["jq", "-r", expression], input=data, text=True).returncode)
sys.stdout.write(data)
"""


def _hermetic_git(tmp_path: Path) -> dict[str, str]:
    """An environment where git reads no user or system configuration, such as a global ignore file."""

    home = tmp_path / "home"
    home.mkdir(exist_ok=True)
    return {
        "PATH": os.environ["PATH"],
        "HOME": str(home),
        "XDG_CONFIG_HOME": str(home / ".config"),
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_AUTHOR_NAME": "test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
    }


def _git(repository: Path, env: dict[str, str], *arguments: str) -> str:
    done = subprocess.run(["git", *arguments], cwd=repository, env=env, check=True, capture_output=True, text=True)
    return done.stdout.strip()


def _commit(repository: Path, env: dict[str, str], files: dict[str, str], message: str) -> str:
    """Commit *files*; the *message* keeps two commits of the same tree, parent and second apart."""

    for name, text in files.items():
        _write(repository / name, text)
    _git(repository, env, "add", "-A")
    _git(repository, env, "commit", "-q", "--allow-empty", "-m", message)
    return _git(repository, env, "rev-parse", "HEAD")


def _run_record(run: int, commit: str, **changes: object) -> dict:
    """A push run of the verify workflow with head_branch main, for a commit of `_lookup`'s origin by letter.

    Its audit job failed, so GitHub reports the run itself as failed; only its compile job decides reuse.
    """

    return {
        "id": run,
        "head_sha": commit,
        "event": "push",
        "head_branch": "main",
        "status": "completed",
        "conclusion": "failure",
        "path": _WORKFLOW_PATH,
        "repository": {"full_name": _REPO},
        "head_repository": {"full_name": _REPO},
        **changes,
    }


_MAIN_FILES = {"Root.lean": "theorem ok : True := trivial\n"}


def _lookup(
    workflow: dict,
    tmp_path: Path,
    runs: list[dict],
    *,
    base: str = "b",
    failed: tuple[int, ...] = (),
    cancelled: tuple[int, ...] = (),
    expired: tuple[int, ...] = (),
    main_files: dict[str, str] | None = None,
    main_commits: dict[str, dict[str, str]] | None = None,
    changes: dict[str, str] | None = None,
    depth: int | None = 1,
    history: list[str] | None = None,
) -> tuple[subprocess.CompletedProcess[str], str]:
    """Run the lookup step for a pull request on main's commit d, against its *base* commit.

    Main's commits a to e each write the *main_commits* of their letter, and a also *main_files*; d merges in x, a
    commit of a branch, and y, a commit main never holds, is another branch's tip. The checkout clones main, to *depth*
    if one is given, before e is pushed, and commits the pull request's *changes* on d; *history* receives the commits
    it holds before the step runs. The repository's activity says main pointed at a to e. The runs name commits by
    letter; *failed* runs' compile jobs failed, *cancelled* runs' were cancelled after the upload, and *expired* runs'
    archives expired.
    """

    git = _hermetic_git(tmp_path)
    origin, project = tmp_path / "origin", tmp_path / "project"
    origin.mkdir()
    _git(origin, git, "init", "-q", "-b", "main")
    later = main_commits or {}
    commits = {"a": _commit(origin, git, {**_MAIN_FILES, **(main_files or {}), **later.get("a", {})}, "a")}
    for letter in "bc":
        commits[letter] = _commit(origin, git, later.get(letter, {}), letter)
    _git(origin, git, "switch", "-q", "-c", "side")
    commits["x"] = _commit(origin, git, {"Side.lean": "theorem side : True := trivial\n"}, "x")
    _git(origin, git, "switch", "-q", "main")
    _git(origin, git, "merge", "-q", "--no-ff", "--no-commit", "side")
    commits["d"] = _commit(origin, git, later.get("d", {}), "d")
    _git(origin, git, "switch", "-q", "--detach", commits["b"])
    commits["y"] = _commit(origin, git, {"Other.lean": "theorem other : True := trivial\n"}, "y")
    _git(origin, git, "switch", "-q", "main")
    _git(origin, git, "branch", "other", commits["y"])
    _git(tmp_path, git, "clone", "-q", *([f"--depth={depth}"] if depth else []), origin.as_uri(), "project")
    _commit(project, git, changes or {}, "pull request")
    if history is not None:
        history.extend(_git(project, git, "rev-list", "HEAD").split())
    commits["e"] = _commit(origin, git, later.get("e", {}), "e")

    fixtures = tmp_path / "fixtures"
    fixtures.mkdir()
    runs = [{**record, "head_sha": commits[record["head_sha"]]} for record in runs]
    (fixtures / "runs.json").write_text(json.dumps({"workflow_runs": runs}), encoding="utf-8")
    # Main's activity, newest first, beside an entry of another branch that only the step's own filter keeps out.
    activity = [{"ref": "refs/heads/main", "activity_type": "push", "after": commits[letter]} for letter in "edcba"]
    activity.append({"ref": "refs/heads/other", "activity_type": "push", "after": commits["y"]})
    (fixtures / "activity.json").write_text(json.dumps(activity), encoding="utf-8")
    for run in {record["id"] for record in runs}:
        # A failed audit job, whose display name is build, leaves the build reusable.
        build = "failure" if run in failed else "cancelled" if run in cancelled else "success"
        jobs = [{"name": "build", "conclusion": "failure"}, {"name": "compile", "conclusion": build}]
        (fixtures / f"jobs-{run}.json").write_text(json.dumps({"jobs": jobs}), encoding="utf-8")
        artifacts = [
            {"id": 8, "name": "autoform-ileans", "expired": False},
            {"id": 9, "name": "autoform-root-build", "expired": run in expired},
        ]
        (fixtures / f"artifacts-{run}.json").write_text(json.dumps({"artifacts": artifacts}), encoding="utf-8")
    stubs = tmp_path / "bin"
    _write(stubs / "gh", _STUB_GH)
    (stubs / "gh").chmod(0o755)
    output, temp = tmp_path / "output", tmp_path / "runner-temp"
    output.write_text("", encoding="utf-8")
    temp.mkdir()
    env = {
        **git,
        "PATH": f"{stubs}{os.pathsep}{os.environ['PATH']}",
        "GITHUB_REPOSITORY": _REPO,
        "BASE_SHA": commits[base],
        "GITHUB_OUTPUT": str(output),
        "RUNNER_TEMP": str(temp),
        "GH_TOKEN": "token",
        "STUB_LOG": str(tmp_path / "gh.log"),
        "STUB_FIXTURES": str(fixtures),
    }
    result = _bash(_steps(workflow)["Look for main's build"]["run"], project, env)
    return result, output.read_text(encoding="utf-8")


needs_jq = pytest.mark.skipif(_BASH is None or _JQ is None, reason="needs bash and jq")
_CHECKOUTS = pytest.mark.parametrize("depth", [1, None], ids=["shallow-checkout", "full-checkout"])


@needs_jq
@_CHECKOUTS
def test_the_lookup_prefers_mains_build_of_the_base_commit(workflow: dict, tmp_path: Path, depth: int | None) -> None:
    runs = [_run_record(3, "c"), _run_record(2, "b"), _run_record(1, "a")]

    result, output = _lookup(workflow, tmp_path, runs, depth=depth)

    assert result.returncode == 0, result.stderr
    assert output == "run-id=2\n"
    assert "Starting from the build of main's" in result.stdout


@needs_jq
@_CHECKOUTS
def test_the_lookup_reuses_the_build_of_a_main_commit_pushed_after_the_checkout(
    workflow: dict, tmp_path: Path, depth: int | None
) -> None:
    result, output = _lookup(workflow, tmp_path, [_run_record(5, "e"), _run_record(4, "d")], base="e", depth=depth)

    assert output == "run-id=5\n", result.stdout + result.stderr
    # Fetching the commit leaves a full checkout's history whole.
    is_shallow = _git(tmp_path / "project", _hermetic_git(tmp_path), "rev-parse", "--is-shallow-repository")
    assert is_shallow == ("true" if depth else "false")


@needs_jq
def test_the_lookup_leaves_the_history_of_a_deeper_checkout_as_it_was(workflow: dict, tmp_path: Path) -> None:
    # The checkout holds b, and a behind it; fetching b again with depth 1 would cut a off.
    before: list[str] = []

    result, output = _lookup(workflow, tmp_path, [_run_record(2, "b")], depth=4, history=before)

    assert output == "run-id=2\n", result.stdout + result.stderr
    assert _git(tmp_path / "project", _hermetic_git(tmp_path), "rev-list", "HEAD").split() == before


@needs_jq
def test_the_lookup_falls_back_to_mains_newest_build_that_passed(workflow: dict, tmp_path: Path) -> None:
    runs = [_run_record(run, commit) for run, commit in zip((5, 4, 3, 2, 1), "edcba")]

    # The base's build failed, the newest's archive expired, and the next one's build was cancelled.
    result, output = _lookup(workflow, tmp_path, runs, failed=(2,), cancelled=(4,), expired=(5,))

    assert result.returncode == 0, result.stderr
    assert output == "run-id=3\n"


@needs_jq
@pytest.mark.parametrize(("good", "picked"), [(2, "run-id=2\n"), (1, "")], ids=["tenth", "eleventh"])
def test_the_lookup_tries_at_most_ten_of_mains_builds(
    workflow: dict, tmp_path: Path, good: int, picked: str
) -> None:
    runs = [_run_record(run, "c") for run in range(11, 0, -1)]

    result, output = _lookup(workflow, tmp_path, runs, failed=tuple(range(good + 1, 12)))

    assert result.returncode == 0, result.stderr
    assert output == picked


@needs_jq
@pytest.mark.parametrize("commit", ["x", "y"], ids=["merged-in-from-a-branch", "on-another-branch"])
def test_the_lookup_skips_a_build_of_a_commit_main_never_pointed_at(
    workflow: dict, tmp_path: Path, commit: str
) -> None:
    # A run's head_branch alone does not show that main pointed at its commit.
    result, output = _lookup(workflow, tmp_path, [_run_record(3, commit), _run_record(1, "a")])

    assert result.returncode == 0, result.stderr
    assert output == "run-id=1\n"


@needs_jq
@pytest.mark.parametrize(
    ("main_files", "changes", "named"),
    [
        ({"data.csv": "1\n"}, {"data.csv": "2\n"}, "data.csv"),
        ({}, {"lakefile.toml": 'weakLeanArgs = ["-DwarningAsError=true"]\n'}, "lakefile.toml"),
        ({"lakefile.lean": "import Lake\n"}, {"lakefile.lean": "import Lake\n-- weakLeanArgs\n"}, "lakefile.lean"),
        ({}, {"Vendored/lakefile.lean": "import Lake\n"}, "Vendored/lakefile.lean"),
    ],
    ids=["data", "lakefile.toml", "lakefile.lean", "nested-lakefile.lean"],
)
def test_the_lookup_skips_mains_build_when_a_file_lake_may_not_trace_differs(
    workflow: dict, tmp_path: Path, main_files: dict, changes: dict, named: str
) -> None:
    result, output = _lookup(workflow, tmp_path, [_run_record(2, "b")], main_files=main_files, changes=changes)

    assert result.returncode == 0, result.stderr
    assert output == ""
    assert f": other files differ, such as {named}." in result.stdout


@needs_jq
@pytest.mark.parametrize(
    ("main_files", "main_commits", "changes", "reused"),
    [
        # c, whose build the lookup picks, differs from the pull request in data.csv, and b and d do not.
        ({"data.csv": "1\n"}, {"c": {"data.csv": "2\n"}, "d": {"data.csv": "1\n"}}, {}, False),
        # c matches the pull request's data.csv, and b and d do not.
        ({"data.csv": "0\n"}, {"c": {"data.csv": "1\n"}, "d": {"data.csv": "0\n"}}, {"data.csv": "1\n"}, True),
    ],
    ids=["its-commit-differs", "its-commit-matches"],
)
def test_the_lookup_compares_the_pull_request_with_the_commit_whose_build_it_picks(
    workflow: dict, tmp_path: Path, main_files: dict, main_commits: dict, changes: dict, reused: bool
) -> None:
    runs = [_run_record(3, "c"), _run_record(2, "b")]

    result, output = _lookup(
        workflow, tmp_path, runs, failed=(2,), main_files=main_files, main_commits=main_commits, changes=changes
    )

    assert result.returncode == 0, result.stderr
    assert output == ("run-id=3\n" if reused else "")
    assert ("other files differ, such as data.csv." in result.stdout) is not reused


@needs_jq
def test_the_lookup_keeps_reuse_when_only_lean_sources_the_blueprint_markdown_or_github_differ(
    workflow: dict, tmp_path: Path
) -> None:
    changes = {
        "Root.lean": "import Root.New\n",
        "Root/New.lean": "theorem new : True := trivial\n",
        "blueprint/links/new.json": "{}\n",
        "docs/notes.md": "Notes.\n",
        ".github/workflows/other.yml": "# Not Lean: include_str, IO.FS.readFile\nname: other\n",
    }

    result, output = _lookup(workflow, tmp_path, [_run_record(2, "b")], changes=changes)

    assert output == "run-id=2\n", result.stdout + result.stderr


@needs_jq
@pytest.mark.parametrize(
    "changes",
    [
        {"event": "pull_request"},
        {"head_branch": "feature"},
        {"path": ".github/workflows/other.yml"},
        {"head_repository": {"full_name": "fork/project"}},
        {"repository": {"full_name": "other/project"}},
    ],
    ids=["event", "branch", "path", "fork", "repository"],
)
def test_the_lookup_takes_only_this_repositorys_push_runs_on_main(
    workflow: dict, tmp_path: Path, changes: dict
) -> None:
    result, output = _lookup(workflow, tmp_path, [_run_record(2, "b", **changes)])

    assert result.returncode == 0, result.stderr
    assert output == ""
    assert "No build of main to start from" in result.stdout


# One source per name on the guard's list, each matching that name alone.
_READS = {
    "include_str": 'def readme : String := include_str "README.md"\n',
    "bv_check": 'theorem t (x : BitVec 8) : x = x := by bv_check "t.lrat"\n',
    "readFile": '#eval readFile "x"\n',
    "readBinFile": '#eval readBinFile "x"\n',
    "importModules": "#eval importModules #[] {}\n",
    "withImportModules": "#eval withImportModules #[] {} fun _ => pure ()\n",
    "readModuleData": '#eval readModuleData "x.olean"\n',
    "loadDynlib": '#eval loadDynlib "x.so"\n',
    "loadPlugin": '#eval loadPlugin "x.so"\n',
    "symlinkMetadata": '#eval ("x" : System.FilePath).symlinkMetadata\n',
    "IO.getEnv": '#eval IO.getEnv "HOME"\n',
    "open IO": 'open IO in\n#eval getEnv "HOME"\n',
    "wrapped open": 'open Lean Elab Command Meta Term\n  IO FS in\n#eval lines "blueprint/statements.md"\n',
    "export IO": "export IO (getEnv)\n",
    "namespace IO": 'namespace IO\n#eval getEnv "HOME"\nend IO\n',
    "_root_.IO": 'open _root_.IO in\n#eval getEnv "HOME"\n',
    "«IO»": '#eval «IO».FS.lines "x"\n',
    "open FS": 'open FS in\n#eval lines "x"\n',
    "open Process": 'open Process in\n#eval output {cmd := "ls"}\n',
    "readDir": '#eval ("." : System.FilePath).readDir\n',
    "walkDir": '#eval ("." : System.FilePath).walkDir\n',
    "pathExists": '#eval ("x" : System.FilePath).pathExists\n',
    "isDir": '#eval ("x" : System.FilePath).isDir\n',
    "metadata": '#eval ("x" : System.FilePath).metadata\n',
    "FS.lines": '#eval FS.lines "x"\n',
    "FS.Handle": '#eval FS.Handle.mk "x" .read\n',
    "FS.withFile": '#eval FS.withFile "x" .read fun _ => pure ()\n',
    "Process.output": '#eval Process.output {cmd := "ls"}\n',
    "Process.run": '#eval Process.run {cmd := "ls"}\n',
    "Process.spawn": '#eval Process.spawn {cmd := "ls"}\n',
    # Git treats a file with a NUL byte as binary, and `git grep -I` would skip it.
    "binary": 'def readme : String := include_str "README.md"\n-- \x00\n',
}


@needs_jq
@pytest.mark.parametrize("source", list(_READS.values()), ids=list(_READS))
def test_the_lookup_skips_a_project_whose_sources_read_while_they_elaborate(
    workflow: dict, tmp_path: Path, source: str
) -> None:
    # A module in a folder, as a project keeps them.
    changes = {"Root/Deep/Reads.lean": source}

    result, output = _lookup(workflow, tmp_path, [_run_record(2, "b")], changes=changes)

    assert result.returncode == 0, result.stderr
    assert output == "" and "may read files" in result.stdout
    assert not (tmp_path / "gh.log").exists()


@needs_jq
def test_the_lookup_keeps_reuse_for_mathematics_that_only_looks_like_a_read(workflow: dict, tmp_path: Path) -> None:
    mathematics = (
        "open Filter Topology in\n"
        "open Set -- FS notation, from a Process paper\n"
        "/-- On an open set, the Process converges. -/\n"
        "theorem t (S : FS.subtype) (P : MarkovProcess.run) : True := trivial\n"
        "example : True := isDirected_mono trivial\n"
    )

    result, output = _lookup(workflow, tmp_path, [_run_record(2, "b")], changes={"Maths.lean": mathematics})

    assert output == "run-id=2\n", result.stdout + result.stderr


@needs_jq
def test_the_lookup_skips_a_project_that_tracks_files_under_lake(workflow: dict, tmp_path: Path) -> None:
    changes = {".lake/build/lib/lean/Root.olean": "x"}

    result, output = _lookup(workflow, tmp_path, [_run_record(2, "b")], changes=changes)

    assert output == "" and "git tracks files under .lake" in result.stdout


_STUB_LAKE = f"""#!{sys.executable}
import hashlib, json, os, pathlib, shutil, sys
arguments = sys.argv[1:]
with open(os.environ["STUB_LOG"], "a") as log:
    log.write(json.dumps([arguments, os.environ.get("LAKE_CACHE_DIR")]) + "\\n")
build = pathlib.Path(".lake/build")
graph = os.environ["STUB_GRAPH"].split(",")
def lake_hash(content):
    return hashlib.sha256(content).hexdigest()[:16]
def stem(module):
    return build / "lib/lean" / module.replace(".", "/")
def artifacts(module):
    return [stem(module).with_name(stem(module).name + suffix) for suffix in (".olean", ".ilean")]
if arguments[:2] == ["translate-config", "toml"]:
    extra = os.environ.get("STUB_BUILD_DIR_LINE", "")
    pathlib.Path(arguments[2]).write_text('name = "Root"\\n' + extra, encoding="utf-8")
elif arguments == ["check-build"]:
    pass
elif arguments[:1] == ["clean"]:
    shutil.rmtree(build, ignore_errors=True)
elif arguments == ["build", "--no-build"]:
    # Lake refuses where a module of the graph would need building.
    sys.exit(0 if all(path.is_file() for module in graph for path in artifacts(module)) else 1)
elif arguments == ["build"]:
    warm = any(build.rglob("*.olean"))
    if os.environ.get("STUB_FAIL_ALL") or (warm and os.environ.get("STUB_FAIL_WARM")):
        sys.exit(1)
    for module in graph:
        trace = stem(module).with_name(stem(module).name + ".trace")
        if not trace.exists():
            trace.parent.mkdir(parents=True, exist_ok=True)
            content, ilean = ("built " + module).encode(), json.dumps({{"module": module}}).encode()
            olean_path, ilean_path = artifacts(module)
            olean_path.write_bytes(content)
            ilean_path.write_bytes(ilean)
            outputs = {{"m": False, "o": [lake_hash(content) + ".olean"], "i": lake_hash(ilean) + ".ilean", "c": "x.c"}}
            trace.write_text(json.dumps({{"synthetic": False, "outputs": outputs}}), encoding="utf-8")
        if module in os.environ.get("STUB_UNMARKED", "").split(","):
            continue
        for path in artifacts(module):
            path.with_name(path.name + ".hash").write_text(lake_hash(path.read_bytes()), encoding="utf-8")
    if os.environ.get("STUB_MARK_ALL"):
        for path in list(build.rglob("*.olean")) + list(build.rglob("*.ilean")):
            path.with_name(path.name + ".hash").write_text("0" * 16, encoding="utf-8")
else:
    sys.exit(f"unexpected lake call: {{arguments}}")
"""


def _build_lean(
    workflow: dict, tmp_path: Path, repo_root: Path, *, fetched: str, archive: bool | bytes = True, **stub: str
) -> tuple[subprocess.CompletedProcess[str], list[tuple[list[str], str | None]], Path]:
    project = tmp_path / "project"
    _write(project / ".github/autoform_audit.py", (repo_root / "autoform_cli/templates/github/autoform_audit.py").read_text())
    temp = tmp_path / "runner-temp"
    temp.mkdir()
    fetched_archive = temp / "autoform-main-build/autoform-root-build.tgz"
    if isinstance(archive, bytes):
        fetched_archive.parent.mkdir(parents=True)
        fetched_archive.write_bytes(archive)
    elif archive:
        files = {**_module_files("Root", b"Root"), **_module_files("Root.Old", b"Root.Old")}
        _tgz(fetched_archive, files)
    stubs = tmp_path / "bin"
    _write(stubs / "lake", _STUB_LAKE)
    (stubs / "lake").chmod(0o755)
    log = tmp_path / "lake.log"
    env = {
        "PATH": f"{stubs}{os.pathsep}{os.environ['PATH']}",
        "RUNNER_TEMP": str(temp),
        "GITHUB_ENV": str(tmp_path / "github-env"),
        "MAIN_BUILD_FETCHED": fetched,
        "STUB_LOG": str(log),
        "STUB_GRAPH": "Root",
        **stub,
    }
    result = _bash(_steps(workflow)["Build Lean"]["run"], project, env)
    calls = [tuple(json.loads(line)) for line in log.read_text(encoding="utf-8").splitlines()]
    return result, calls, project / ".lake/build"


needs_bash = pytest.mark.skipif(_BASH is None, reason="needs bash")


@needs_bash
@pytest.mark.parametrize(
    ("fetched", "archive", "stub"),
    [("", True, {}), ("failure", True, {}), ("success", False, {}), ("success", True, {"STUB_BUILD_DIR_LINE": 'buildDir = "out"\n'})],
    ids=["push", "fetch-failed", "no-archive", "moved-build-dir"],
)
def test_without_mains_build_the_root_package_builds_from_scratch(
    workflow: dict, tmp_path: Path, repo_root: Path, fetched: str, archive: bool, stub: dict
) -> None:
    result, calls, _ = _build_lean(workflow, tmp_path, repo_root, fetched=fetched, archive=archive, **stub)

    assert result.returncode == 0, result.stdout + result.stderr
    # A failed download, or one that brought no archive, warns; a package that moves its build directory says why.
    messages = [line for line in result.stdout.splitlines() if line.startswith(("::warning::", "::notice::"))]
    if not fetched:
        assert messages == []
    elif fetched == "failure" or not archive:
        assert messages == ["::warning::Main's build could not be downloaded; building the root package from scratch."]
    else:
        assert messages == ["::notice::Not reusing main's build: the package moves its build directory."]
    assert [arguments for arguments, _ in calls] == [
        ["translate-config", "toml", calls[0][0][2]],
        ["check-build"],
        ["clean", "Root"],
        ["build"],
    ]
    assert all(cache is None for _, cache in calls)  # a push's build is today's, untouched


@needs_bash
def test_starting_from_mains_build_keeps_this_builds_modules_and_removes_the_rest(
    workflow: dict, tmp_path: Path, repo_root: Path
) -> None:
    result, calls, build = _build_lean(workflow, tmp_path, repo_root, fetched="success")

    assert result.returncode == 0, result.stdout + result.stderr
    assert [arguments for arguments, _ in calls][2:] == [["build"], ["build", "--no-build"]]
    warm_cache, check_cache = calls[2][1], calls[3][1]
    assert warm_cache and check_cache and warm_cache != check_cache
    assert "removed lib/lean/Root/Old, which this build does not have" in result.stdout
    assert (build / "lib/lean/Root.olean").read_bytes() == b"Root"  # reused, not rebuilt
    assert not (build / "lib/lean/Root/Old.olean").exists() and not (build / "ir/Root/Old.c").exists()
    assert "::warning::" not in result.stdout


@needs_bash
def test_starting_from_mains_build_replaces_a_build_directory_already_there(
    workflow: dict, tmp_path: Path, repo_root: Path
) -> None:
    stray = tmp_path / "project/.lake/build/lib/lean/Stray.olean"
    _write(stray, "stray")

    result, _, build = _build_lean(workflow, tmp_path, repo_root, fetched="success")

    assert result.returncode == 0 and "::warning::" not in result.stdout, result.stdout + result.stderr
    assert not stray.exists() and (build / "lib/lean/Root.olean").read_bytes() == b"Root"


@needs_bash
@pytest.mark.parametrize(
    ("stub", "warning"),
    [
        ({"STUB_FAIL_WARM": "1"}, "The build starting from main's failed, perhaps on this pull request's own error"),
        ({"STUB_MARK_ALL": "1"}, "Main's build could not be reused as it is"),
        # Lake fetches Root but marks none of its files, so the prune removes a module the build needs.
        ({"STUB_UNMARKED": "Root"}, "The removed modules took one this build needs"),
    ],
    ids=["warm-build-fails", "lake-marks-everything", "a-needed-module-removed"],
)
def test_main_s_build_that_cannot_be_reused_falls_back_to_a_build_from_scratch(
    workflow: dict, tmp_path: Path, repo_root: Path, stub: dict, warning: str
) -> None:
    result, calls, build = _build_lean(workflow, tmp_path, repo_root, fetched="success", **stub)

    assert result.returncode == 0, result.stdout + result.stderr
    assert f"::warning::{warning}; building the root package from scratch." in result.stdout
    assert [arguments for arguments, _ in calls][-2:] == [["clean", "Root"], ["build"]]
    fresh = calls[-1][1]
    assert fresh and all(fresh != cache for _, cache in calls[:-2])
    assert (build / "lib/lean/Root.olean").read_bytes() == b"built Root"
    assert not (build / "lib/lean/Root/Old.olean").exists()


@needs_bash
@pytest.mark.parametrize(
    ("lookup", "fetched", "warning"),
    [
        # On a push GitHub skips both steps.
        ("skipped", "skipped", None),
        ("success", "skipped", None),
        ("failure", "skipped", "Looking for main's build failed"),
        ("success", "failure", "Main's build could not be downloaded"),
    ],
    ids=["push", "no-build-of-main", "lookup-failed", "download-failed"],
)
def test_a_failed_lookup_or_download_warns_before_the_build_from_scratch(
    workflow: dict, tmp_path: Path, repo_root: Path, lookup: str, fetched: str, warning: str | None
) -> None:
    result, calls, _ = _build_lean(workflow, tmp_path, repo_root, fetched=fetched, MAIN_BUILD_LOOKUP=lookup)

    assert result.returncode == 0, result.stdout + result.stderr
    warnings = [line for line in result.stdout.splitlines() if line.startswith("::warning::")]
    assert warnings == ([f"::warning::{warning}; building the root package from scratch."] if warning else [])
    assert [arguments for arguments, _ in calls][2:] == [["clean", "Root"], ["build"]]


@needs_bash
@pytest.mark.parametrize("fetched", ["", "success"], ids=["push", "pull-request"])
def test_a_build_that_fails_from_scratch_fails_the_step(
    workflow: dict, tmp_path: Path, repo_root: Path, fetched: str
) -> None:
    result, calls, _ = _build_lean(workflow, tmp_path, repo_root, fetched=fetched, STUB_FAIL_ALL="1")

    assert result.returncode != 0, result.stdout + result.stderr
    assert [arguments for arguments, _ in calls][-2:] == [["clean", "Root"], ["build"]]


@needs_bash
def test_a_damaged_archive_of_main_falls_back_to_a_build_from_scratch(
    workflow: dict, tmp_path: Path, repo_root: Path
) -> None:
    result, calls, _ = _build_lean(workflow, tmp_path, repo_root, fetched="success", archive=b"not a tar archive")

    assert result.returncode == 0, result.stdout + result.stderr
    assert "::warning::Main's build could not be restored; building the root package from scratch." in result.stdout
    assert [arguments for arguments, _ in calls][2:] == [["clean", "Root"], ["build"]]


# Real Lake: a pull request's build, starting from main's, archives the modules a build from scratch does.

_WARM_SOURCES = {
    "Warm.lean": "import Warm.Keep\nimport Warm.Gone\n",
    "Warm/Keep.lean": "theorem keep_ok : True := trivial\n",
    "Warm/Gone.lean": "def gone : Nat := 1\ntheorem gone_ok : gone = 1 := rfl\n",
}
_CHANGES = {
    "none": ({}, (), ("Warm", "Warm.Gone", "Warm.Keep")),
    "deleted": ({"Warm.lean": "import Warm.Keep\n"}, ("Warm/Gone.lean",), ("Warm", "Warm.Keep")),
    "renamed": (
        {"Warm.lean": "import Warm.Keep\nimport Warm.Moved\n", "Warm/Moved.lean": _WARM_SOURCES["Warm/Gone.lean"]},
        ("Warm/Gone.lean",),
        ("Warm", "Warm.Keep", "Warm.Moved"),
    ),
    "orphaned": ({"Warm.lean": "import Warm.Keep\n"}, (), ("Warm", "Warm.Keep")),
    "edited": ({"Warm/Keep.lean": "theorem keep_ok : True := by trivial\n"}, (), ("Warm", "Warm.Gone", "Warm.Keep")),
}


@pytest.mark.skipif(not _REAL_LEAN or _BASH is None, reason="needs bash, lake and the fixture's Lean toolchain")
@pytest.mark.parametrize("artifact_cache", [False, True], ids=["plain", "artifact-cache"])
@pytest.mark.parametrize("change", list(_CHANGES))
def test_a_pull_request_starting_from_mains_build_archives_the_modules_a_clean_build_does(
    workflow: dict, helper: ModuleType, tmp_path: Path, repo_root: Path, change: str, artifact_cache: bool
) -> None:
    project = tmp_path / "project"
    settings = "enableArtifactCache = true\nrestoreAllArtifacts = true\n" if artifact_cache else ""
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(project / "lakefile.toml", f'name = "Warm"\ndefaultTargets = ["Warm"]\n{settings}\n[[lean_lib]]\nname = "Warm"\n')
    for name, text in _WARM_SOURCES.items():
        _write(project / name, text)
    _write(project / ".github/autoform_audit.py", (repo_root / "autoform_cli/templates/github/autoform_audit.py").read_text())
    # Lake reads its cache settings from LAKE_* variables where a package sets none, so none come in from outside.
    outside = {key: value for key, value in os.environ.items() if not key.startswith("LAKE_")}
    env = {**outside, "LAKE_CACHE_DIR": str(tmp_path / "main-lake-cache")}
    built = subprocess.run(["lake", "build"], cwd=project, env=env, capture_output=True, text=True, timeout=600)
    assert built.returncode == 0, built.stdout + built.stderr
    temp = tmp_path / "runner-temp"
    archive = temp / "autoform-main-build/autoform-root-build.tgz"
    archive.parent.mkdir(parents=True)
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr

    written, deleted, expected = _CHANGES[change]
    for name, text in written.items():
        _write(project / name, text)
    for name in deleted:
        (project / name).unlink()
    shutil.rmtree(project / ".lake/build")  # the pull request's runner starts without one
    step_env = {**outside, "RUNNER_TEMP": str(temp), "GITHUB_ENV": str(tmp_path / "github-env")}
    step_env["MAIN_BUILD_FETCHED"] = "success"
    result = _bash(_steps(workflow)["Build Lean"]["run"], project, step_env)

    assert result.returncode == 0, result.stdout + result.stderr
    assert "::warning::" not in result.stdout, result.stdout
    ours = tmp_path / "pull-request.tgz"
    packed = _run(project, "lake", "pack", str(ours))
    assert packed.returncode == 0, packed.stdout + packed.stderr
    assert helper.modules_from_archive(ours, "Warm") == expected
    output = result.stdout + result.stderr
    assert ("Built Warm.Keep" in output) == (change == "edited"), output
    assert ("removed lib/lean/Warm/Gone" in result.stdout) == (change in {"deleted", "renamed", "orphaned"})
