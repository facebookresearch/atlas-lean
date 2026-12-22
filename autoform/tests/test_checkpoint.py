"""A report survives its writer, but not a change to the assigned task or checkout."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from dataclasses import asdict, replace
from hashlib import sha256
from pathlib import Path

import pytest

from autoform_cli import checkpoint
from autoform_cli.work import work_context
from tests.work_fixture import _project

pytestmark = pytest.mark.skipif(os.name != "posix", reason="private checkpoint files require POSIX")

REPORT = checkpoint.Summary(
    acceptance="Prove Project.prove without changing its statement.",
    completed="Defined the bound.",
    failed_approaches="Induction needs a stronger hypothesis.",
    remaining="Generalize the bound.\nCheck the base case.",
    evidence="Project.lean; no build run.",
)


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, text=True).strip()


def commit(repo):
    git(repo, "add", "-A")
    git(repo, "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-qm", "Fixture")
    return git(repo, "rev-parse", "HEAD")


@pytest.fixture
def task(tmp_path):
    repo = _project(tmp_path)
    (repo / "blueprint").rename(repo / "graph")
    store = tmp_path / "reports"
    store.mkdir(mode=0o700)
    git(repo, "init", "-q", "-b", "main")
    base = commit(repo)
    revision, item = work_context(repo / "graph", "chapter/prove")
    (repo / "Project.lean").write_text("def bound : Nat := 9\n", encoding="utf-8")
    pins = checkpoint.Assignment("attempt-1", item.article_id, item.phase, item.article_revision,
                                 revision, base, commit(repo))
    return store, repo, pins


def test_recover_without_original_checkout_or_process(task, tmp_path):
    store, repo, pins = task
    ref = checkpoint.save(*task, REPORT)
    assert checkpoint.save(*task, REPORT) == ref
    path = store / f"{ref}.json"
    record = json.loads(path.read_bytes())
    assert set(record) == {"binding", "summary", "version"} and record["summary"] == asdict(REPORT)
    assert path.stat().st_mode & 0o777 == 0o600 and not git(repo, "status", "--porcelain")
    git(repo, "bundle", "create", str(tmp_path / "work.bundle"), "--all")
    restored = tmp_path / "private"
    restored.mkdir(mode=0o700)
    shutil.copy(path, restored)
    shutil.rmtree(store)
    shutil.rmtree(repo)
    git(tmp_path, "clone", "-q", "work.bundle", "other")
    script = """
import json, sys
from pathlib import Path
from dataclasses import asdict
from autoform_cli.checkpoint import Assignment, load
pins = Assignment(**json.loads(sys.argv[3]))
print(json.dumps(asdict(load(Path(sys.argv[1]), Path(sys.argv[2]), pins, sys.argv[4]))))
"""
    output = subprocess.check_output([sys.executable, "-c", script, restored, tmp_path / "other",
                                      json.dumps(asdict(pins)), ref], cwd=Path(__file__).resolve().parents[1])
    assert json.loads(output) == asdict(REPORT)


def test_wrong_assignment_or_graph(task):
    store, repo, pins = task
    ref = checkpoint.save(*task, REPORT)
    for change in (dict(task="attempt-2"), dict(phase="statement"), dict(base=pins.head), dict(base="HEAD"),
                   dict(article_revision="stale"), dict(source_revision="stale"), dict(article_id="chapter/prove")):
        with pytest.raises(ValueError):
            checkpoint.load(store, repo, replace(pins, **change), ref)
    _, item = work_context(repo / "graph", "chapter/blocked")
    blocked = replace(pins, article_id=item.article_id, article_revision=item.article_revision)
    with pytest.raises(ValueError, match="graph"):
        checkpoint.save(store, repo, blocked, REPORT)
    page = repo / "graph/roadmap/chapter/prove.md"
    page.write_text(page.read_text(encoding="utf-8") + "\nRevised statement.\n", encoding="utf-8")
    with pytest.raises(ValueError, match="graph"):
        checkpoint.save(store, repo, replace(pins, head=commit(repo)), REPORT)


def test_stale_report_and_matching_old_clone(task, tmp_path):
    store, repo, pins = task
    ref = checkpoint.save(*task, REPORT)
    git(tmp_path, "clone", "-q", "--no-local", "project", "old")
    (repo / "extra").touch()
    with pytest.raises(ValueError, match="dirty"):
        checkpoint.load(*task, ref)
    current = replace(pins, head=commit(repo))
    with pytest.raises(ValueError, match="head"):
        checkpoint.load(store, tmp_path / "old", current, ref)
    with pytest.raises(ValueError, match="assignment"):
        checkpoint.load(store, repo, current, ref)
    with pytest.raises(ValueError, match="head"):
        checkpoint.save(*task, REPORT)
    git(repo, "checkout", "-q", "--detach", pins.head)
    with pytest.raises(ValueError, match="base"):
        checkpoint.save(store, repo, replace(pins, base=current.head), REPORT)


def test_incomplete_oversize_and_corrupt_reports(task):
    store, _, _ = task
    for invalid in (" ", 0, "λ" * 8192):
        with pytest.raises(ValueError):
            checkpoint.save(*task, replace(REPORT, evidence=invalid))
    assert not list(store.iterdir())
    ref = checkpoint.save(*task, REPORT)
    path = store / f"{ref}.json"
    path.write_bytes(path.read_bytes()[:-1])
    with pytest.raises(ValueError, match="integrity"):
        checkpoint.load(*task, ref)
    for data in (b"{}", b"x" * 16385, json.dumps({"summary": asdict(REPORT)}).encode()):
        digest = sha256(data).hexdigest()
        (store / f"{digest}.json").write_bytes(data)
        with pytest.raises(ValueError):
            checkpoint.load(*task, digest)


def test_credentials_checked_before_escaping_and_after_decoding(task):
    store, _, _ = task
    token = "ghp_" + "x" * 36
    for prefix in ("\n", "\t"):
        with pytest.raises(ValueError, match="credential"):
            checkpoint.save(*task, replace(REPORT, evidence=prefix + token))
    assert not list(store.iterdir())
    ref = checkpoint.save(*task, REPORT)
    data = (store / f"{ref}.json").read_bytes().replace(b"Project.lean", b"\\n" + token.encode())
    digest = sha256(data).hexdigest()
    (store / f"{digest}.json").write_bytes(data)
    with pytest.raises(ValueError, match="credential"):
        checkpoint.load(*task, digest)


def test_store_boundaries(task, tmp_path):
    store, repo, pins = task
    with pytest.raises(ValueError, match="reference"):
        checkpoint.load(*task, "../outside")
    link = tmp_path / "linked"
    link.symlink_to(store)
    with pytest.raises(ValueError):
        checkpoint.save(link, repo, pins, REPORT)
    git(repo, "worktree", "add", "-q", "--detach", str(tmp_path / "other"))
    private = repo / ".git/private"
    private.mkdir(mode=0o700)
    for checkout in (repo, tmp_path / "other"):
        with pytest.raises(ValueError, match="outside"):
            checkpoint.save(private, checkout, pins, REPORT)
    ref = checkpoint.save(*task, REPORT)
    path = store / f"{ref}.json"
    path.rename(tmp_path / "original")
    path.symlink_to(tmp_path / "original")
    with pytest.raises(OSError):
        checkpoint.load(*task, ref)
    path.unlink()
    os.mkfifo(path)
    with pytest.raises(ValueError, match="regular"):
        checkpoint.load(*task, ref)


def test_unreadable_untracked_directory(task):
    hidden = task[1] / "hidden"
    hidden.mkdir()
    (hidden / "extra").touch()
    hidden.chmod(0)
    try:
        if os.access(hidden, os.R_OK):
            pytest.skip("this user can read a directory with mode 000")
        with pytest.raises(ValueError, match="unreadable"):
            checkpoint.save(*task, REPORT)
    finally:
        hidden.chmod(0o700)


def test_store_in_case_alias_of_checkout(task, monkeypatch):
    _, repo, pins = task
    alias = repo.with_name(repo.name.upper())
    if not alias.exists():
        # Model the same directory identity on a case-sensitive test volume.
        alias.mkdir()
        stat = Path.stat
        monkeypatch.setattr(Path, "stat", lambda path, **kw: stat(repo if path == alias else path, **kw))
    directory = alias / "reports"
    directory.mkdir(mode=0o700)
    with pytest.raises(ValueError, match="outside"):
        checkpoint.save(directory, repo, pins, REPORT)
    assert not list(directory.iterdir())


def test_interruption_preserves_previous_report(task, monkeypatch):
    ref = checkpoint.save(*task, REPORT)

    def fail(_):
        raise OSError("disk full")

    monkeypatch.setattr(os, "fsync", fail)
    with pytest.raises(OSError, match="disk full"):
        checkpoint.save(*task, replace(REPORT, remaining="Changed."))
    assert list(task[0].iterdir()) == [task[0] / f"{ref}.json"]
    assert checkpoint.load(*task, ref) == REPORT
