"""Tests for host-neutral Git-ref claim leases."""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import signal
import socket
import subprocess
import sys
import threading
import time
import urllib.parse
from collections.abc import Sequence
from pathlib import Path
from types import SimpleNamespace

import pytest

from autoform_cli import claims
from autoform_cli.__main__ import _default_claim_scratch, _origin_url, main


def _git(*args: str, cwd: Path | None = None, input_text: str | None = None) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=cwd,
        input=input_text,
        capture_output=True,
        text=True,
        check=True,
        env={
            **os.environ,
            "GIT_AUTHOR_NAME": "test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        },
    )
    return proc.stdout.strip()


@pytest.fixture
def board_repo(tmp_path: Path) -> Path:
    repo = tmp_path / "claims.git"
    _git("init", "--bare", "--quiet", str(repo))
    return repo


def _board(tmp_path: Path, repo: Path, owner: str) -> claims.ClaimBoard:
    return claims.ClaimBoard(repo, owner, tmp_path / f"scratch-{owner}")


@pytest.mark.parametrize(
    "remote",
    [
        "git@example.com:org/repo.git",
        "github-work:org/repo.git",
        "[2001:db8::1]:org/repo.git",
        "g:repo.git",
    ],
)
def test_repository_remote_grammar_matches_scp_forms(tmp_path: Path, remote: str) -> None:
    assert claims._repository_is_remote(remote, windows=False)
    if claims._repository_is_remote(remote):  # on Windows, `g:repo.git` is a drive-relative path
        # A board named so is kept as given, not resolved as a local path.
        assert claims.ClaimBoard(remote, "worker", tmp_path / "scratch").repo_url == remote


@pytest.mark.parametrize(
    "path",
    [
        r"C:\projects\claims.git",
        "C:/projects/claims.git",
        r"\\?\C:\projects\claims.git",
        r"\\.\C:\projects\claims.git",
        r"\\server\share\claims.git",
    ],
)
def test_repository_remote_grammar_rejects_rooted_windows_paths(path: str) -> None:
    assert not claims._repository_is_remote(path, windows=False)


def test_drive_relative_path_is_local_only_on_windows() -> None:
    assert claims._repository_is_remote("C:claims.git", windows=False)
    assert not claims._repository_is_remote("C:claims.git", windows=True)


def test_claim_board_does_not_treat_windows_drive_as_scp_remote(tmp_path: Path) -> None:
    raw = r"C:\projects\claims.git"
    board = claims.ClaimBoard(
        raw,
        "worker",
        tmp_path / "scratch",
    )

    assert board.repo_url == str(Path(raw).expanduser().resolve())
    assert Path(board.repo_url).is_absolute()


def test_non_directory_scratch_is_a_clean_transport_error(
    tmp_path: Path,
    board_repo: Path,
) -> None:
    scratch = tmp_path / "scratch"
    scratch.write_text("not a directory", encoding="utf-8")
    board = claims.ClaimBoard(board_repo, "worker", scratch)

    with pytest.raises(claims.ClaimTransportError, match="prepare.*scratch"):
        board.read("author/node")


@pytest.mark.skipif(
    os.name == "nt" or not hasattr(os, "geteuid") or os.geteuid() == 0,
    reason="needs a non-root POSIX user and mode-bit permissions",
)
def test_inaccessible_scratch_parent_is_a_clean_transport_error(
    tmp_path: Path,
    board_repo: Path,
) -> None:
    locked = tmp_path / "locked"
    locked.mkdir()
    board = claims.ClaimBoard(board_repo, "worker", locked / "scratch")
    locked.chmod(0)
    try:
        with pytest.raises(claims.ClaimTransportError, match="prepare.*scratch"):
            board.read("author/node")
    finally:
        locked.chmod(0o755)


def test_concurrent_first_use_initializes_one_shared_scratch(
    tmp_path: Path,
    board_repo: Path,
) -> None:
    scratch = tmp_path / "scratch"
    workers = 12
    start = threading.Barrier(workers)
    failures: list[BaseException] = []

    def read_missing_claim() -> None:
        try:
            start.wait(timeout=5)
            board = claims.ClaimBoard(board_repo, "worker", scratch)
            assert board.read("author/missing") is None
        except BaseException as error:
            failures.append(error)

    threads = [threading.Thread(target=read_missing_claim) for _ in range(workers)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout=10)

    assert all(not thread.is_alive() for thread in threads)
    assert failures == []
    assert _git("rev-parse", "--is-bare-repository", cwd=scratch) == "true"


def _plant_message(repo: Path, key: str, message: str) -> str:
    tree = _git("mktree", cwd=repo, input_text="")
    commit = _git("commit-tree", tree, "-m", message, cwd=repo)
    _git("update-ref", claims.CLAIM_REF_PREFIX + key, commit, cwd=repo)
    return commit


def _plant_lease(repo: Path, key: str, **changes: object) -> str:
    lease: dict[str, object] = {
        "schema": claims.CLAIM_SCHEMA,
        "owner": "original-owner",
        "host": "test-host",
        "pid": 1,
        "acquired_at": 100.0,
        "expires_at": 200.0,
        "resource": key,
    }
    lease.update(changes)
    return _plant_message(repo, key, json.dumps(lease))


def _holds(board: claims.ClaimBoard, key: str) -> bool:
    """Whether *board*'s worker owns the live lease at *key*."""
    lease = board.read(key)
    return lease is not None and lease["owner"] == board.worker_id and not board.expired(lease)


def test_acquire_read_list_and_release_round_trip(tmp_path: Path, board_repo: Path) -> None:
    board = _board(tmp_path, board_repo, "worker-a")

    assert board.acquire("author/node", note="proof")
    lease = board.read("author/node")
    assert lease is not None
    assert lease["schema"] == claims.CLAIM_SCHEMA
    assert lease["owner"] == "worker-a"
    assert lease["resource"] == "author/node"
    assert lease["note"] == "proof"
    assert _holds(board, "author/node")

    listed = board.list()
    assert [(item["_key"], item["_expired"]) for item in listed] == [("author/node", False)]
    assert board.release("author/node")
    assert board.read("author/node") is None
    assert board.release("author/node")


def test_of_two_acquires_that_found_a_claim_free_only_the_first_to_push_wins(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Each push is leased on the ref its check saw, so the later of two pushes
    # that both found the claim free is refused and the earlier lease stays.
    first, second = (_board(tmp_path, board_repo, owner) for owner in ("worker-a", "worker-b"))
    push = first._cas_push_refs
    won: list[bool] = []

    def the_second_pushes_first(updates: Sequence[tuple[str, str | None, str]], *, atomic: bool = False):
        won.append(second.acquire("race"))
        return push(updates, atomic=atomic)

    monkeypatch.setattr(first, "_cas_push_refs", the_second_pushes_first)

    assert not first.acquire("race")
    assert won == [True]
    assert first.read("race")["owner"] == "worker-b"


def test_expired_lease_can_be_taken_over(tmp_path: Path, board_repo: Path) -> None:
    # Only a lease an older client wrote can expire.
    _plant_lease(board_repo, "expired", owner="worker-a")
    first = _board(tmp_path, board_repo, "worker-a")
    second = _board(tmp_path, board_repo, "worker-b")

    assert not _holds(first, "expired")
    assert second.acquire("expired")
    assert second.read("expired")["owner"] == "worker-b"


def test_a_new_lease_stays_held_until_released(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire("held")
    lease = board.read("held")

    # 3000-01-01T00:00:00Z, which older clients read as a live lease.
    assert lease["expires_at"] == 32503680000
    assert claims.ClaimBoard._lease_is_valid(lease, "held")
    monkeypatch.setattr(claims.time, "time", lambda: 32503679999.0)
    assert _holds(board, "held")
    assert not _board(tmp_path, board_repo, "worker-b").acquire("held")


def test_malformed_lease_is_unverifiable_and_not_takeover_eligible(tmp_path: Path, board_repo: Path) -> None:
    _plant_message(board_repo, "malformed", "not json")
    board = _board(tmp_path, board_repo, "worker-a")

    for operation in (
        lambda: board.read("malformed"),
        lambda: board.release("malformed"),
        lambda: board.acquire("malformed"),
    ):
        with pytest.raises(claims.MalformedLeaseError):
            operation()

    listed = board.list()
    assert listed[0]["schema"] == "unreadable"
    assert listed[0]["_malformed"] is True
    assert listed[0]["_expired"] is False


def test_a_lease_of_another_schema_is_named_and_still_held(tmp_path: Path, board_repo: Path, capsys) -> None:
    """Such a lease is malformed, and so held, as before; only the message changes, naming the schema found."""
    _plant_lease(board_repo, "node", schema="legacy-block/v1")
    board = _board(tmp_path, board_repo, "worker-a")
    named = "claim 'node' has unsupported lease schema 'legacy-block/v1'"

    for operation in (
        lambda: board.read("node"),
        lambda: board.acquire("node"),
        lambda: board.release("node"),
    ):
        with pytest.raises(claims.MalformedLeaseError) as refused:
            operation()
        assert str(refused.value) == named

    assert main(_args(board_repo, tmp_path / "scratch", "list")) == 0
    (listed,) = json.loads(capsys.readouterr().out)
    assert (listed["_error"], listed["schema"], listed["_malformed"]) == (named, "unreadable", True)


def test_owner_only_reacquire_and_release(tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    now = 2_000.0
    monkeypatch.setattr(claims.time, "time", lambda: now)
    owner = _board(tmp_path, board_repo, "owner")
    peer = _board(tmp_path, board_repo, "peer")
    assert owner.acquire("owned")
    first = owner._remote_oid("owned")

    assert not peer.release("owned")
    assert not peer.acquire("owned")
    monkeypatch.setattr(claims.time, "time", lambda: now + 5)
    assert owner.acquire("owned")
    assert owner._remote_oid("owned") != first
    assert owner.read("owned")["acquired_at"] == now + 5
    assert owner.release("owned")


def test_single_key_operations_read_only_the_exact_claim_ref(tmp_path: Path, board_repo: Path) -> None:
    # ls-remote for refs/autoform-claims/k also lists the peer's
    # refs/autoform-claims/a/refs/autoform-claims/k, which ends in the same path.
    peer = _board(tmp_path, board_repo, "peer")
    assert peer.acquire("a/refs/autoform-claims/k")
    board = _board(tmp_path, board_repo, "worker-a")

    assert board.read("k") is None
    assert board.acquire("k")
    assert _holds(board, "k")
    assert board.acquire("k")
    assert board.release("k")
    assert _holds(peer, "a/refs/autoform-claims/k")


@pytest.mark.parametrize("explicit", [True, False], ids=["explicit-clock", "default-clock"])
@pytest.mark.parametrize("now", [float("nan"), float("inf"), float("-inf")])
def test_expired_rejects_a_nonfinite_comparison_clock(
    monkeypatch: pytest.MonkeyPatch, now: float, explicit: bool
) -> None:
    if not explicit:
        monkeypatch.setattr(claims.time, "time", lambda: now)

    with pytest.raises(ValueError, match="comparison clock must be finite"):
        claims.ClaimBoard.expired({"expires_at": 200.0}, **({"now": now} if explicit else {}))


def test_author_claim_keys_are_ref_safe_and_resist_slug_collisions() -> None:
    node_ids = ["a b", "a-b", "A/B", "A B", "Évariste Galois", "!!!", "x" * 200]
    keys = [claims.author_claim_key(node_id) for node_id in node_ids]

    assert len(keys) == len(set(keys))
    assert all(key.startswith("author/") for key in keys)
    assert all(claims.CLAIM_KEY_RE.fullmatch(key) for key in keys)
    assert all(".." not in key for key in keys)


@pytest.mark.parametrize(
    "key",
    [
        "has space",
        "a/../b",
        "/leading",
        "trailing/",
        "refs/heads/x@{1}",
        ".hidden",
        "ends.",
        "lease.lock",
        "lease.LOCK",
        "a.Lock/b",
    ],
)
def test_invalid_keys_are_rejected(tmp_path: Path, board_repo: Path, key: str) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    with pytest.raises(ValueError, match="invalid claim key"):
        board.acquire(key)


def test_relative_local_repo_path_is_resolved_before_entering_scratch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = tmp_path / "claims.git"
    _git("init", "--bare", "--quiet", str(repo))
    monkeypatch.chdir(tmp_path)
    board = claims.ClaimBoard("claims.git", "worker-a", tmp_path / "scratch")

    assert board.acquire("relative")
    assert board.read("relative")["owner"] == "worker-a"


def test_transport_failure_raises_without_local_fallback(tmp_path: Path) -> None:
    board = claims.ClaimBoard(tmp_path / "missing" / "claims.git", "worker-a", tmp_path / "scratch")

    with pytest.raises(claims.ClaimTransportError):
        board.acquire("key")
    assert not (board.scratch / claims.CLAIM_REF_PREFIX / "key").exists()


@pytest.mark.parametrize(
    "changes",
    [
        {"schema": "other"},
        {"resource": "different"},
        {"owner": ""},
        {"expires_at": "later"},
        {"acquired_at": float("nan")},
        {"acquired_at": float("inf")},
        {"acquired_at": float("-inf")},
        {"expires_at": float("nan")},
        {"expires_at": float("inf")},
        {"expires_at": float("-inf")},
    ],
)
def test_schema_resource_or_required_field_mismatch_is_malformed(
    tmp_path: Path,
    board_repo: Path,
    changes: dict[str, object],
) -> None:
    _plant_lease(board_repo, "wrong", **changes)
    board = _board(tmp_path, board_repo, "worker-a")

    with pytest.raises(claims.MalformedLeaseError):
        board.read("wrong")
    with pytest.raises(claims.MalformedLeaseError):
        board.release("wrong")
    with pytest.raises(claims.MalformedLeaseError):
        board.acquire("wrong")
    assert board.list()[0]["_malformed"] is True


@pytest.mark.parametrize("field", ["schema", "owner", "resource", "acquired_at", "expires_at"])
def test_planted_lease_with_duplicate_decision_field_is_rejected_by_strict_json_parser(
    tmp_path: Path, board_repo: Path, field: str
) -> None:
    values = {
        "schema": '"autoform-claim/v1"',
        "owner": '"worker-a"',
        "resource": '"duplicate"',
        "acquired_at": "100.0",
        "expires_at": "200.0",
    }
    pairs = [f'"{name}":{value}' for name, value in values.items()]
    pairs.append(f'"{field}":{values[field]}')
    _plant_message(board_repo, "duplicate", "{" + ",".join(pairs) + "}")
    board = _board(tmp_path, board_repo, "worker-a")

    with pytest.raises(claims.MalformedLeaseError, match="invalid lease JSON"):
        board.read("duplicate")

    assert board.list()[0]["_malformed"] is True


def test_planted_nonfinite_lease_is_rejected_by_strict_json_parser(
    tmp_path: Path, board_repo: Path
) -> None:
    message = (
        '{"schema":"autoform-claim/v1","owner":"worker-a","resource":"strict-json",'
        '"acquired_at":0,"expires_at":NaN}'
    )
    _plant_message(board_repo, "strict-json", message)
    board = _board(tmp_path, board_repo, "worker-a")

    with pytest.raises(claims.MalformedLeaseError, match="invalid lease JSON"):
        board.read("strict-json")


def test_a_lease_that_is_not_utf8_is_malformed_read_alone_as_in_a_listing(tmp_path: Path, board_repo: Path) -> None:
    lease = {"schema": claims.CLAIM_SCHEMA, "owner": "caf\xe9", "resource": "node", "acquired_at": 0, "expires_at": 1}
    message = tmp_path / "lease"
    message.write_bytes(json.dumps(lease, ensure_ascii=False).encode("latin-1"))
    tree = _git("mktree", cwd=board_repo, input_text="")
    # Told nothing, Git reads the byte as Latin-1 and stores it as UTF-8.
    commit = _git("-c", "i18n.commitEncoding=latin-1", "commit-tree", tree, "-F", str(message), cwd=board_repo)
    _git("update-ref", claims.CLAIM_REF_PREFIX + "node", commit, cwd=board_repo)
    board = _board(tmp_path, board_repo, "worker-a")

    with pytest.raises(claims.MalformedLeaseError, match="invalid lease JSON"):
        board.read("node")
    assert board.list()[0]["_malformed"] is True


def test_acquire_rejects_nonfinite_clock_before_commit_or_push(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    monkeypatch.setattr(claims.time, "time", lambda: float("nan"))

    with pytest.raises(ValueError, match="claim timestamp must be finite"):
        board.acquire("bad-clock")

    assert _git("for-each-ref", "--format=%(refname)", claims.CLAIM_REF_PREFIX + "bad-clock", cwd=board_repo) == ""


@pytest.mark.parametrize("now", [32503680000.0, 1e308])
def test_acquire_rejects_a_clock_past_the_fixed_expiry_before_commit_or_push(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, capsys, now: float
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    monkeypatch.setattr(claims.time, "time", lambda: now)
    refusal = "the clock reads 3000-01-01 or later, the expiry every new claim records"

    with pytest.raises(ValueError, match=refusal):
        board.acquire("bad-clock")
    # The CLI refuses it as it refuses any acquire it cannot make.
    assert main(_args(board_repo, tmp_path / "scratch", "acquire", "bad-clock")) == 1
    assert capsys.readouterr().out == f"error: {refusal}\n"

    assert _git("for-each-ref", "--format=%(refname)", claims.CLAIM_REF_PREFIX, cwd=board_repo) == ""


def _refs(repo: Path) -> dict[str, str]:
    listing = _git("for-each-ref", "--format=%(refname) %(objectname)", cwd=repo)
    return dict(line.split(" ", 1) for line in listing.splitlines())


@pytest.mark.parametrize(("method", "key"), [("acquire", "a"), ("release", "a"), ("acquire", "c")])
def test_list_sees_a_claim_change_made_just_before_its_fetch(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, method: str, key: str
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b"])
    before = _refs(board_repo)
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    changed: list[bool] = []

    def change_before_the_fetch(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "fetch" and not changed:
            changed.append(getattr(owner, method)(key))
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", change_before_the_fetch)
    listed = reader.list()

    assert changed == [True]
    assert _refs(board_repo) != before
    assert {claims.CLAIM_REF_PREFIX + lease["_key"]: lease["_oid"] for lease in listed} == _refs(board_repo)
    assert not any(lease["_malformed"] for lease in listed)


def test_list_returns_the_leases_it_fetched_when_refs_change_while_leases_are_parsed(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b"])
    before = _refs(board_repo)
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def reacquire_while_parsing(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "cat-file":
            assert owner.acquire("b")
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", reacquire_while_parsing)
    listed = reader.list()

    assert _refs(board_repo) != before
    assert {claims.CLAIM_REF_PREFIX + lease["_key"]: lease["_oid"] for lease in listed} == before
    assert not any(lease["_malformed"] for lease in listed)


def test_list_lists_every_claim_while_a_peer_keeps_reacquiring_one(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b", "c"])
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def reacquire_after_each_git_command(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        proc = git(args, **kwargs)
        assert owner.acquire("a")
        return proc

    monkeypatch.setattr(reader, "_git", reacquire_after_each_git_command)
    listed = reader.list()

    assert [lease["_key"] for lease in listed] == ["a", "b", "c"]
    assert not any(lease["_malformed"] for lease in listed)


def _list_git_commands(tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, count: int) -> int:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many([f"k{index}" for index in range(count)])
    reader = _board(tmp_path, board_repo, f"reader-{count}")
    git = reader._git
    commands: list[list[str]] = []

    def counting_git(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        commands.append(args)
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", counting_git)
    assert len(reader.list()) == count
    return len(commands)


def test_list_runs_as_many_git_commands_for_many_claims_as_for_one(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    small, large = tmp_path / "small.git", tmp_path / "large.git"
    for repo in (small, large):
        _git("init", "--bare", "--quiet", str(repo))

    assert _list_git_commands(tmp_path, small, monkeypatch, 1) == _list_git_commands(
        tmp_path, large, monkeypatch, 30
    )


def test_list_leaves_no_refs_behind_for_a_claim_ref_with_an_invalid_key(tmp_path: Path, board_repo: Path) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    oid = _refs(board_repo)[claims.CLAIM_REF_PREFIX + "a"]
    _git("update-ref", claims.CLAIM_REF_PREFIX + "not+a+key", oid, cwd=board_repo)
    reader = _board(tmp_path, board_repo, "worker-b")

    assert [lease["_key"] for lease in reader.list()] == ["a"]
    assert reader._git(["for-each-ref", "refs/"]).stdout == ""


def test_list_leaves_no_refs_behind_when_reading_them_fails(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    failed: list[bool] = []

    def first_listing_fails(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "for-each-ref" and not failed:
            failed.append(True)
            raise claims.ClaimTransportError("simulated for-each-ref failure")
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", first_listing_fails)
    with pytest.raises(claims.ClaimTransportError, match="simulated for-each-ref failure"):
        reader.list()

    assert git(["for-each-ref", "refs/"]).stdout == ""


def test_list_ignores_claim_refs_another_process_writes_into_the_shared_scratch(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b"])
    stale = _refs(board_repo)[claims.CLAIM_REF_PREFIX + "b"]
    reader = _board(tmp_path, board_repo, "worker-b")
    assert [lease["_key"] for lease in reader.list()] == ["a", "b"]
    assert owner.release("b")
    git = reader._git

    def peer_writes_after_fetch(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        proc = git(args, **kwargs)
        if args[0] == "fetch":
            # Another process on this scratch, such as `read`, writes the released lease's ref meanwhile.
            git(["update-ref", claims.CLAIM_REF_PREFIX + "b", stale])
        return proc

    monkeypatch.setattr(reader, "_git", peer_writes_after_fetch)

    assert [lease["_key"] for lease in reader.list()] == ["a"]


def test_list_retries_a_fetch_the_board_refused_because_a_ref_moved(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    fetches: list[list[str]] = []

    def refused_once(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "fetch":
            fetches.append(args)
            if len(fetches) == 1:
                # A stateless protocol v0 server refuses a want its refs no longer reach.
                return subprocess.CompletedProcess(
                    ["git", *args], 128, "", "fatal: remote error: upload-pack: not our ref 1234\n"
                )
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", refused_once)

    assert [lease["_key"] for lease in reader.list()] == ["a"]
    assert len(fetches) == 2


@pytest.mark.parametrize(
    "operation",
    [lambda reader: len(reader.list()) == 20, lambda reader: reader.read("k0")["owner"] == "worker-a"],
    ids=["list", "read"],
)
def test_reading_the_board_offers_it_no_local_refs_to_negotiate_from(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, operation
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many([f"k{index}" for index in range(20)])
    reader = _board(tmp_path, board_repo, "worker-b")
    reader._ensure_scratch()
    # A scratch keeps the claim refs an older `list` mirrored and the private
    # refs of a `list` killed before its cleanup ran. Under protocol v0
    # offering them all takes rounds in which a peer's acquire fails the fetch.
    reader._git(["fetch", "--quiet", str(board_repo), f"+{claims.CLAIM_REF_PREFIX}*:{claims.CLAIM_REF_PREFIX}*"])
    reader._git(["fetch", "--quiet", str(board_repo), f"+{claims.CLAIM_REF_PREFIX}*:refs/autoform-list/killed/*"])
    assert owner.acquire_many([f"k{index}" for index in range(20)])
    monkeypatch.setenv("GIT_TRACE_PACKET", "1")
    monkeypatch.setenv("GIT_CONFIG_COUNT", "1")
    monkeypatch.setenv("GIT_CONFIG_KEY_0", "protocol.version")
    monkeypatch.setenv("GIT_CONFIG_VALUE_0", "0")
    git = reader._git
    traces: list[str] = []

    def traced(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        proc = git(args, **kwargs)
        if args[0] == "fetch":
            traces.append(proc.stderr)
        return proc

    monkeypatch.setattr(reader, "_git", traced)

    assert operation(reader)
    assert len(traces) == 1 and "packet:" in traces[0] and "> have " not in traces[0]


@pytest.mark.parametrize("work_tree", [False, True])
def test_the_board_ignores_git_variables_that_name_another_repository(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, work_tree: bool
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a"])
    rival = _board(tmp_path, board_repo, "worker-b")
    rival._ensure_scratch()
    # A Git hook runs with GIT_DIR, and sometimes GIT_WORK_TREE, naming its own
    # repository. Before, the board's Git wrote its objects there, or, with a
    # work tree, could not prepare its scratch at all.
    hooked = tmp_path / "hooked"
    _git("init", "--quiet", str(hooked))
    monkeypatch.setenv("GIT_DIR", str(hooked / ".git"))
    if work_tree:
        monkeypatch.setenv("GIT_WORK_TREE", str(hooked))

    assert [lease["owner"] for lease in rival.list()] == ["worker-a"]
    assert rival.acquire_many(["a"]).blocking == ("a",)
    assert rival.acquire_many(["b"])
    assert rival.release_many(["b"])

    monkeypatch.delenv("GIT_DIR")
    monkeypatch.delenv("GIT_WORK_TREE", raising=False)
    assert _refs(hooked) == {}
    assert _git("count-objects", cwd=hooked).startswith("0 objects")


def test_the_board_works_in_a_pre_receive_hooks_quarantine(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a"])
    # A pre-receive hook runs in the receiving repository's quarantine, in which
    # Git refuses every ref update. Before, the scratch could not be prepared.
    monkeypatch.setenv("GIT_QUARANTINE_PATH", str(tmp_path / "incoming"))
    rival = _board(tmp_path, board_repo, "worker-b")

    assert [lease["owner"] for lease in rival.list()] == ["worker-a"]
    assert rival.acquire_many(["b"])


def test_the_default_board_is_the_origin_of_the_checkout_even_under_a_hook(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Without --repo, claims go to the origin of the checkout they run in. A Git
    # hook's GIT_DIR names the hook's repository, whose origin is another board.
    checkout = tmp_path / "checkout"
    hooked = tmp_path / "hooked"
    for repository in (checkout, hooked):
        _git("init", "--quiet", str(repository))
        _git("remote", "add", "origin", f"https://example.test/{repository.name}.git", cwd=repository)
    monkeypatch.setenv("GIT_DIR", str(hooked / ".git"))
    monkeypatch.chdir(checkout)

    assert _origin_url() == "https://example.test/checkout.git"


def test_the_default_board_is_not_taken_from_a_repository_above_a_git_ceiling(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # GIT_CEILING_DIRECTORIES hides the repositories above it, such as a home
    # directory kept in Git; below one, Git finds no checkout, so claims need --repo.
    home = tmp_path / "home"
    _git("init", "--quiet", str(home))
    _git("remote", "add", "origin", "https://example.test/home.git", cwd=home)
    work = home / "work"
    work.mkdir()
    monkeypatch.chdir(work)
    monkeypatch.delenv("GIT_CEILING_DIRECTORIES", raising=False)
    assert _origin_url() == "https://example.test/home.git"

    monkeypatch.setenv("GIT_CEILING_DIRECTORIES", str(home.resolve()))

    with pytest.raises(ValueError, match="--repo is required"):
        _origin_url()


_TIMED_OUT = "git remote could not run: timed out after 10 seconds"


@pytest.mark.parametrize(
    ("returncode", "stderr", "reason"),
    [(-1, _TIMED_OUT.encode(), _TIMED_OUT), (-9, b"", "git was stopped by signal 9")],
    ids=["timeout", "signal"],
)
def test_claim_cli_list_labels_an_origin_git_could_not_read(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch, returncode: int, stderr: bytes, reason: str
) -> None:
    # Read as no origin, a slow `git remote get-url` sent Formalize on without
    # claims, though a board may well be there.
    def run_git(root: object, *arguments: str, **kwargs: object) -> subprocess.CompletedProcess[bytes]:
        return subprocess.CompletedProcess(["git", *arguments], returncode, b"", stderr)

    monkeypatch.setattr("autoform_cli.__main__.run_git", run_git)

    assert main(["claim", "list", "--worker-id", "w", "--scratch", str(tmp_path / "scratch")]) == 1
    captured = capsys.readouterr()
    assert (captured.out, captured.err) == ("", f"error: transport: cannot read the origin remote: {reason}\n")


def test_an_origin_url_with_a_byte_that_is_not_utf8_is_read_as_its_path(monkeypatch: pytest.MonkeyPatch) -> None:
    # Decoded strictly, such a URL was an error with no label, which Formalize reads as no origin.
    def run_git(root: object, *arguments: str, **kwargs: object) -> subprocess.CompletedProcess[bytes]:
        return subprocess.CompletedProcess(["git", *arguments], 0, b"/srv/caf\xff/claims.git\n", b"")

    monkeypatch.setattr("autoform_cli.__main__.run_git", run_git)

    assert _origin_url() == "/srv/caf\udcff/claims.git"


def test_claim_cli_keeps_its_default_scratch_for_an_origin_url_that_is_not_utf8(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Encoded strictly, the URL's surrogate stopped every claim command run
    # without --scratch, as the skills run them, before it reached the board.
    def run_git(root: object, *arguments: str, **kwargs: object) -> subprocess.CompletedProcess[bytes]:
        return subprocess.CompletedProcess(["git", *arguments], 0, b"/srv/caf\xff/claims.git\n", b"")

    monkeypatch.setattr("autoform_cli.__main__.run_git", run_git)
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path / "cache"))

    assert main(["claim", "list", "--worker-id", "w"]) == 1
    assert capsys.readouterr().err.startswith("error: transport: cannot fetch the claim board: ")
    assert len(list((tmp_path / "cache/autoform/claims").iterdir())) == 1
    # Any other URL keeps the scratch it had.
    key = f"https://example.test/claims.git\0w\0{socket.gethostname()}".encode()
    expected = tmp_path / "cache/autoform/claims" / hashlib.sha256(key).hexdigest()[:24]
    assert _default_claim_scratch("https://example.test/claims.git", "w") == expected


def test_claim_list_names_a_lock_through_a_file_url_origin_that_is_not_utf8(
    tmp_path: Path, board_repo: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Git ignores a file URL's host, so the byte that is not UTF-8 can sit there on any filesystem. Encoded
    # strictly, its surrogate stopped the lock lookup after the listing had printed.
    _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + "node")

    def run_git(root: object, *arguments: str, **kwargs: object) -> subprocess.CompletedProcess[bytes]:
        return subprocess.CompletedProcess(["git", *arguments], 0, b"file://caf\xff" + os.fsencode(board_repo), b"")

    monkeypatch.setattr("autoform_cli.__main__.run_git", run_git)
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path / "cache"))

    assert main(["claim", "list", "--worker-id", "w"]) == 0
    out, err = capsys.readouterr()
    assert out == "[]\n"
    assert "warning: Git lock file " in err
    assert "blocks updates of refs/autoform-claims/node" in err


def test_claim_cli_names_a_board_path_whose_home_cannot_be_found(tmp_path: Path, capsys) -> None:
    board = "~autoform-no-such-user/claims.git"

    assert main(["claim", "list", "--repo", board, "--worker-id", "w", "--scratch", str(tmp_path / "scratch")]) == 1
    err = capsys.readouterr().err
    # One line, not the RuntimeError traceback of Path.expanduser.
    assert err.startswith(f"error: cannot resolve the claim board path '{board}': ")
    assert err.count("\n") == 1


def test_list_reads_a_lease_through_an_annotated_tag_as_read_does(tmp_path: Path, board_repo: Path) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    lease = _refs(board_repo)[claims.CLAIM_REF_PREFIX + "a"]
    tag = _git("mktag", cwd=board_repo, input_text=f"object {lease}\ntype commit\ntag t\ntagger t <t@t> 0 +0000\n\nt\n")
    _git("update-ref", claims.CLAIM_REF_PREFIX + "a", tag, cwd=board_repo)
    reader = _board(tmp_path, board_repo, "worker-b")

    assert reader.read("a") is not None
    [listed] = reader.list()
    assert listed["_malformed"] is False
    assert listed["_oid"] == tag


def test_list_drops_a_released_claim_it_listed_before(tmp_path: Path, board_repo: Path) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b"])
    reader = _board(tmp_path, board_repo, "worker-b")
    assert [lease["_key"] for lease in reader.list()] == ["a", "b"]

    assert owner.release("b")

    assert [lease["_key"] for lease in reader.list()] == ["a"]
    assert reader._git(["for-each-ref", "refs/"]).stdout == ""


def test_list_reports_a_claim_ref_to_a_non_commit_as_malformed(tmp_path: Path, board_repo: Path) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("live")
    blob = _git("hash-object", "-w", "--stdin", cwd=board_repo, input_text="not a commit")
    _git("update-ref", claims.CLAIM_REF_PREFIX + "blob", blob, cwd=board_repo)

    listed = {lease["_key"]: lease for lease in _board(tmp_path, board_repo, "worker-b").list()}

    assert listed["blob"]["_malformed"] is True
    assert listed["blob"]["_oid"] == blob
    assert listed["live"]["_malformed"] is False


def _plant_packed_leases(repo: Path, keys: Sequence[str]) -> dict[str, str]:
    """Plant leases under packed refs, which hold names that differ only in case on any filesystem."""
    oids = {}
    for key in keys:
        oids[key] = _plant_lease(repo, key)
        _git("update-ref", "-d", claims.CLAIM_REF_PREFIX + key, cwd=repo)
    (repo / "packed-refs").write_text(
        "# pack-refs with: peeled fully-peeled sorted \n"
        + "".join(f"{oid} {claims.CLAIM_REF_PREFIX}{key}\n" for key, oid in sorted(oids.items()))
    )
    return oids


@pytest.mark.parametrize("ignorecase", ["true", "false"])
def test_list_lists_claim_keys_that_differ_only_in_case_on_any_filesystem(
    tmp_path: Path, board_repo: Path, ignorecase: str
) -> None:
    # A case-sensitive board can hold both refs; a case-insensitive scratch cannot store them under their names.
    oids = _plant_packed_leases(board_repo, ["lean/Foo", "lean/foo"])
    reader = _board(tmp_path, board_repo, "worker-b")
    reader._ensure_scratch()
    reader._git(["config", "core.ignorecase", ignorecase])

    listed = reader.list()

    assert [(item["_key"], item["_oid"], item["_malformed"]) for item in listed] == [
        ("lean/Foo", oids["lean/Foo"], False),
        ("lean/foo", oids["lean/foo"], False),
    ]
    assert reader._git(["for-each-ref", "refs/"]).stdout == ""


def test_list_names_no_claim_for_a_branch_whose_name_ends_in_a_claim_path(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    oids = _plant_packed_leases(board_repo, ["lean/Foo", "lean/foo"])
    # ls-remote's patterns match the end of a ref, so this branch matches
    # refs/autoform-claims/*. Its name cut at the prefix's length was a key
    # whose fetch always failed, so the listing ended in contention.
    _git("update-ref", "refs/heads/refs/autoform-claims/zz", oids["lean/Foo"], cwd=board_repo)
    # Named by splitlines(), this ref was a key c whose fetch always failed too.
    _git("update-ref", claims.CLAIM_REF_PREFIX + "c\u2028x", oids["lean/Foo"], cwd=board_repo)
    reader = _board(tmp_path, board_repo, "worker-b")
    # As on a case-insensitive filesystem, the keys are then named and fetched by name.
    monkeypatch.setattr(reader, "_scratch_ignores_case", lambda: True)
    warnings: list[str] = []

    assert [item["_key"] for item in reader.list(warn=warnings.append)] == ["lean/Foo", "lean/foo"]
    # The branch is no claim ref left out; the name holding U+2028 is.
    assert warnings == ["left out 1 claim ref(s) whose name is not a valid claim key"]


def test_list_leaves_out_a_claim_ref_whose_name_is_not_utf8_and_says_how_many(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = _new_board_repo(tmp_path, "reftable")
    oid = _plant_lease(repo, "a")
    _git("update-ref", claims.CLAIM_REF_PREFIX + "bad\udcff", oid, cwd=repo)
    # A reftable scratch stores the name, as one on ext4 does; APFS refuses it.
    monkeypatch.setenv("GIT_CONFIG_COUNT", "1")
    monkeypatch.setenv("GIT_CONFIG_KEY_0", "init.defaultRefFormat")
    monkeypatch.setenv("GIT_CONFIG_VALUE_0", "reftable")
    scratch = tmp_path / "scratch"

    assert main(_args(repo, scratch, "list")) == 0
    captured = capsys.readouterr()
    assert [lease["_key"] for lease in json.loads(captured.out)] == ["a"]
    assert [line for line in captured.err.splitlines() if line.startswith("warning:")] == [
        "warning: left out 1 claim ref(s) whose name is not a valid claim key"
    ]
    # The listing's private refs are deleted, the one with that name too.
    assert subprocess.run(["git", "for-each-ref"], cwd=scratch, capture_output=True, check=True).stdout == b""


def test_list_reads_a_ref_name_holding_a_line_separator_as_one_name(tmp_path: Path, board_repo: Path) -> None:
    a, b = _plant_lease(board_repo, "a"), _plant_lease(board_repo, "b")
    # Git allows U+2028 in a ref name, and str.splitlines() splits there: this
    # ref read as `a` holding b's lease.
    _git("update-ref", claims.CLAIM_REF_PREFIX + "a\u2028x", b, cwd=board_repo)
    reader = _board(tmp_path, board_repo, "worker-b")
    warnings: list[str] = []

    listed = reader.list(warn=warnings.append)

    assert [(lease["_key"], lease["_oid"], lease["_malformed"]) for lease in listed] == [
        ("a", a, False),
        ("b", b, False),
    ]
    assert warnings == ["left out 1 claim ref(s) whose name is not a valid claim key"]
    assert _git("for-each-ref", "refs/autoform-list/", cwd=reader.scratch) == ""


def test_a_ref_name_holding_a_line_separator_is_no_claim_of_the_key_it_ends_in(
    tmp_path: Path, board_repo: Path
) -> None:
    c = _plant_lease(board_repo, "c")
    # ls-remote matches a pattern against a name's end, and splitlines() cut
    # this one at U+2028, so it read as b's claim, holding c's lease.
    _git("update-ref", f"{claims.CLAIM_REF_PREFIX}b\u2028/{claims.CLAIM_REF_PREFIX}b", c, cwd=board_repo)
    reader = _board(tmp_path, board_repo, "worker-b")

    assert reader.list(["b"]) == []
    assert [(lease["_key"], lease["_oid"]) for lease in reader.list(["b", "c"])] == [("c", c)]
    assert reader.acquire("b")


@pytest.mark.parametrize(
    "lookalike",
    ["refs/{ref}", "refs/tags/{ref}", "refs/heads/{ref}", "refs/remotes/{ref}", "refs/remotes/{ref}/HEAD"],
    ids=["refs", "tag", "branch", "remote-branch", "remote-head"],
)
def test_a_target_released_before_its_fetch_is_not_read_from_a_ref_ending_in_its_path(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, lookalike: str
) -> None:
    ref = claims.CLAIM_REF_PREFIX + "b"
    # For a name the board lacks, Git fetches such a ref instead.
    _git("update-ref", lookalike.format(ref=ref), _plant_lease(board_repo, "b", owner="mallory"), cwd=board_repo)
    a, _ = _plant_lease(board_repo, "a"), _plant_lease(board_repo, "b")
    reader = _board(tmp_path, board_repo, "worker-b")
    remote_oids = reader._remote_oids
    released: list[str] = []

    def released_after_naming(keys: Sequence[str], git: object = None) -> dict[str, str]:
        oids = remote_oids(keys, git)
        if not released:
            # Another worker releases b after ls-remote named it.
            released.append(ref)
            _git("update-ref", "-d", ref, cwd=board_repo)
        return oids

    monkeypatch.setattr(reader, "_remote_oids", released_after_naming)

    assert [(lease["_key"], lease["_oid"]) for lease in reader.list(["a", "b"])] == [("a", a)]


@pytest.mark.parametrize(("name", "names_the_board"), [("bad\udcff", True), ("b", False)])
def test_list_names_the_board_when_its_scratch_cannot_store_a_name_that_is_not_a_claim_key(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, name: str, names_the_board: bool
) -> None:
    repo = _new_board_repo(tmp_path, "reftable")
    oid = _plant_lease(repo, "a")
    _git("update-ref", claims.CLAIM_REF_PREFIX + name, oid, cwd=repo)
    reader = _board(tmp_path, repo, "worker-b")
    git = reader._git

    def cannot_store(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] != "fetch" or "--stdin" in args:
            return git(args, **kwargs)
        # What Git 2.53 says on APFS for a name that is not UTF-8, writing no ref.
        ref = args[-1].rpartition(":")[2].removesuffix("*") + name
        err = f"error: cannot lock ref '{ref}': Unable to create '{ref}.lock': Operation not permitted\n"
        return subprocess.CompletedProcess(["git", *args], 1, "", err)

    monkeypatch.setattr(reader, "_git", cannot_store)
    warnings: list[str] = []

    if names_the_board:
        assert [lease["_key"] for lease in reader.list(warn=warnings.append)] == ["a"]
        assert warnings == ["left out 1 claim ref(s) whose name is not a valid claim key"]
        assert git(["for-each-ref", "refs/"]).stdout == ""
    else:
        # A claim key that Git could not store is no name to leave out.
        with pytest.raises(claims.ClaimTransportError, match="cannot lock ref"):
            reader.list(warn=warnings.append)


@pytest.mark.parametrize(
    "refusal",
    [
        "error: some local refs could not be updated; try running\n"
        " 'git remote prune board' to remove any old, conflicting branches\n",
        "error: cannot lock ref '{ref}': there is a non-empty directory './{ref}' blocking reference '{ref}'\n",
    ],
    ids=["git-2.53", "apple-git-2.50-folder-first"],
)
def test_list_names_the_board_when_a_key_and_a_folder_differ_only_in_case(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, refusal: str
) -> None:
    oids = _plant_packed_leases(board_repo, ["lean/Foo", "lean/foo/bar"])
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def refused(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] != "fetch" or "--stdin" in args:
            return git(args, **kwargs)
        # What a case-insensitive scratch's Git does with the folder lean/foo
        # beside the key lean/Foo: it writes one of the two refs, which one
        # depending on the version, then refuses in words that name no case
        # clash. Apple's 2.50 names the non-empty directory when the folder
        # sorts first.
        namespace = args[-1].rpartition(":")[2].removesuffix("*")
        git([*args[:-1], f"+{claims.CLAIM_REF_PREFIX}lean/Foo:{namespace}lean/Foo"])
        return subprocess.CompletedProcess(["git", *args], 1, "", refusal.format(ref=f"{namespace}lean/foo"))

    monkeypatch.setattr(reader, "_git", refused)

    assert [(lease["_key"], lease["_oid"]) for lease in reader.list()] == [
        ("lean/Foo", oids["lean/Foo"]),
        ("lean/foo/bar", oids["lean/foo/bar"]),
    ]
    assert git(["for-each-ref", "refs/"]).stdout == ""


def test_list_on_a_case_insensitive_scratch_lists_both_keys_when_git_keeps_one_ref_silently(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    oids = _plant_packed_leases(board_repo, ["lean/Foo", "lean/foo"])
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def keeps_one_ref_without_a_word(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        proc = git(args, **kwargs)
        if args[0] == "fetch" and "--stdin" not in args and proc.returncode == 0:
            # What Apple's Git 2.50 leaves on a case-insensitive filesystem: exit 0, one ref, the other's lease.
            namespace = args[-1].rpartition(":")[2].removesuffix("*")
            git(["update-ref", f"{namespace}lean/Foo", oids["lean/foo"]])
            if f"{namespace}lean/foo" in git(["for-each-ref", "--format=%(refname)", namespace]).stdout.split():
                git(["update-ref", "-d", f"{namespace}lean/foo"])
        return proc

    monkeypatch.setattr(reader, "_git", keeps_one_ref_without_a_word)
    monkeypatch.setattr(reader, "_scratch_ignores_case", lambda: True)

    assert [(item["_key"], item["_oid"], item["_malformed"]) for item in reader.list()] == [
        ("lean/Foo", oids["lean/Foo"], False),
        ("lean/foo", oids["lean/foo"], False),
    ]
    assert git(["for-each-ref", "refs/"]).stdout == ""


@pytest.mark.parametrize("released", [False, True], ids=["alone", "another-claim-released-meanwhile"])
def test_list_keeps_a_keys_lease_when_git_folds_a_name_that_is_no_key_into_it(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, released: bool
) -> None:
    oids = _plant_packed_leases(board_repo, ["j", "k", "kelvin"])
    # U+212A KELVIN SIGN is no claim key, and a case-insensitive filesystem folds it into k.
    packed = board_repo / "packed-refs"
    kelvin = f"{claims.CLAIM_REF_PREFIX}\u212a\n"
    packed.write_text(packed.read_text().replace(f"{claims.CLAIM_REF_PREFIX}kelvin\n", kelvin))
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def folds_without_a_word(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if released and args[0] == "ls-remote" and f" {claims.CLAIM_REF_PREFIX}j\n" in packed.read_text():
            # Another worker releases j after the fetch copied the board, so the
            # scratch keeps as many refs as the board then has names.
            _git("update-ref", "-d", f"{claims.CLAIM_REF_PREFIX}j", cwd=board_repo)
        proc = git(args, **kwargs)
        if args[0] == "fetch" and "--stdin" not in args and proc.returncode == 0:
            # What Apple's Git 2.50 leaves: exit 0, and one ref named k holding the other's lease.
            namespace = args[-1].rpartition(":")[2].removesuffix("*")
            git(["update-ref", f"{namespace}k", oids["kelvin"]])
            if f"{namespace}\u212a" in git(["for-each-ref", "--format=%(refname)", namespace]).stdout.split("\n"):
                git(["update-ref", "-d", f"{namespace}\u212a"])
        return proc

    monkeypatch.setattr(reader, "_git", folds_without_a_word)
    monkeypatch.setattr(reader, "_scratch_ignores_case", lambda: True)
    warnings: list[str] = []

    listed = [] if released else [("j", oids["j"])]
    assert [(item["_key"], item["_oid"]) for item in reader.list(warn=warnings.append)] == [*listed, ("k", oids["k"])]
    assert warnings == ["left out 1 claim ref(s) whose name is not a valid claim key"]
    assert git(["for-each-ref", "refs/"]).stdout == ""


def test_list_on_a_case_insensitive_scratch_finds_a_key_whose_folder_a_name_took_in(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    oids = _plant_packed_leases(board_repo, ["Kyat", "k/x"])
    # `K/y@` is no claim key, and a case-insensitive filesystem stores k/x in its folder K.
    packed = board_repo / "packed-refs"
    named = f"{claims.CLAIM_REF_PREFIX}K/y@\n"
    packed.write_text(packed.read_text().replace(f"{claims.CLAIM_REF_PREFIX}Kyat\n", named))
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def folder_takes_it_in(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        proc = git(args, **kwargs)
        if args[0] == "fetch" and "--stdin" not in args and proc.returncode == 0:
            # What Git leaves there: k/x's lease under the name K/x, a key the board does not have.
            namespace = args[-1].rpartition(":")[2].removesuffix("*")
            git(["update-ref", f"{namespace}K/x", oids["k/x"]])
            if f"{namespace}k/x" in git(["for-each-ref", "--format=%(refname)", namespace]).stdout.split("\n"):
                git(["update-ref", "-d", f"{namespace}k/x"])
        return proc

    monkeypatch.setattr(reader, "_git", folder_takes_it_in)
    monkeypatch.setattr(reader, "_scratch_ignores_case", lambda: True)
    warnings: list[str] = []

    assert [(item["_key"], item["_oid"]) for item in reader.list(warn=warnings.append)] == [("k/x", oids["k/x"])]
    assert warnings == ["left out 1 claim ref(s) whose name is not a valid claim key"]
    assert git(["for-each-ref", "refs/"]).stdout == ""


def test_a_claim_acquired_during_a_full_listing_does_not_send_it_to_fetch_by_name(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    oid = _plant_lease(board_repo, "a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    commands: list[list[str]] = []

    def acquired_meanwhile(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        commands.append(args)
        if args[0] == "ls-remote" and [command[0] for command in commands].count("ls-remote") == 1:
            # Another worker acquires b after the fetch copied the board.
            _plant_lease(board_repo, "b")
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", acquired_meanwhile)
    monkeypatch.setattr(reader, "_scratch_ignores_case", lambda: True)

    assert [(lease["_key"], lease["_oid"]) for lease in reader.list()] == [("a", oid)]
    assert not [command for command in commands if command[0] == "fetch" and "--stdin" in command]


def test_scratch_ignores_case_as_its_filesystem_does(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)
    (tmp_path / "Probe").touch()

    assert board._scratch_ignores_case() is (tmp_path / "probe").exists()


@pytest.mark.parametrize(
    ("keys", "collide"),
    [
        (["lean/Foo", "lean/foo"], True),
        (["Lean/Foo", "lean/Bar"], True),
        (["lean/Foo", "lean/foo/bar"], True),
        (["lean/foo", "lean/bar", "other"], False),
        (["lean/foo"], False),
    ],
)
def test_keys_collide_ignoring_case_when_they_or_their_folders_differ_only_in_case(
    keys: list[str], collide: bool
) -> None:
    assert claims._collide_ignoring_case(keys) is collide


@pytest.mark.parametrize("ignores_case", [False, True])
def test_list_names_the_claims_after_its_fetch_only_on_a_case_insensitive_scratch(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, ignores_case: bool
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b"])
    reader = _board(tmp_path, board_repo, "worker-b")
    monkeypatch.setattr(reader, "_scratch_ignores_case", lambda: ignores_case)
    calls = _counting(reader, monkeypatch)

    assert [lease["_key"] for lease in reader.list()] == ["a", "b"]

    commands = [args[0] for args, _ in calls if args[0] in {"fetch", "ls-remote"}]
    # Without colliding keys the fetch's result stands: no second fetch by name.
    assert commands == (["fetch", "ls-remote"] if ignores_case else ["fetch"])


def test_list_that_cannot_name_the_claims_after_its_fetch_leaves_no_refs(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def unreachable_after_the_fetch(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "ls-remote":
            raise claims.ClaimTransportError("git ls-remote failed against claim board: gone")
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", unreachable_after_the_fetch)
    monkeypatch.setattr(reader, "_scratch_ignores_case", lambda: True)

    with pytest.raises(claims.ClaimTransportError, match="gone"):
        reader.list()
    assert git(["for-each-ref", "refs/"]).stdout == ""


def test_list_of_keys_that_differ_only_in_case_drops_a_claim_released_after_naming_it(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    oids = _plant_packed_leases(board_repo, ["lean/Foo", "lean/foo", "other"])
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    named: list[bool] = []

    def released_after_ls_remote(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "fetch" and "--stdin" not in args:
            # What a case-insensitive scratch answers; a case-sensitive one would store both names.
            stderr = "error: the remote has references that only differ in casing\n"
            return subprocess.CompletedProcess(["git", *args], 1, "", stderr)
        proc = git(args, **kwargs)
        if args[0] == "ls-remote" and not named:
            named.append(True)
            _git("update-ref", "-d", claims.CLAIM_REF_PREFIX + "other", cwd=board_repo)
        return proc

    monkeypatch.setattr(reader, "_git", released_after_ls_remote)

    assert [(item["_key"], item["_oid"]) for item in reader.list()] == [
        ("lean/Foo", oids["lean/Foo"]),
        ("lean/foo", oids["lean/foo"]),
    ]
    assert git(["for-each-ref", "refs/"]).stdout == ""


def test_list_reports_why_a_fetch_failed_without_git_s_negotiation_warning(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    warning = "warning: ignoring --negotiation-tip=refs/autoform-list/x/* because it does not match any refs\n"
    reason = "fatal: unable to access the board: " + "x" * 250

    def failing_fetch(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "fetch":
            return subprocess.CompletedProcess(["git", *args], 128, "", warning + reason + "\n")
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", failing_fetch)
    with pytest.raises(claims.ClaimTransportError) as failed:
        reader.list()
    assert str(failed.value).startswith("cannot fetch the claim board: fatal: unable to access the board: ")
    assert "negotiation-tip" not in str(failed.value)


def test_list_reports_a_failed_fetch_without_retrying(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    fetches: list[list[str]] = []

    def failing_fetch(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "fetch":
            fetches.append(args)
            return subprocess.CompletedProcess(["git", *args], 128, "", "fatal: simulated fetch failure\n")
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", failing_fetch)
    with pytest.raises(
        claims.ClaimTransportError, match=r"cannot fetch the claim board.*simulated fetch failure"
    ) as failed:
        reader.list()
    assert not isinstance(failed.value, claims.ClaimContentionError)
    assert len(fetches) == 1


def test_acquire_many_is_all_or_nothing_when_a_peer_holds_one_key(tmp_path: Path, board_repo: Path) -> None:
    peer = _board(tmp_path, board_repo, "worker-b")
    assert peer.acquire("held")
    before = _refs(board_repo)
    board = _board(tmp_path, board_repo, "worker-a")

    result = board.acquire_many(["first", "held", "last"])

    assert result == claims.ClaimBatchResult(False, ("held",), "held by another worker")
    assert not result
    assert _refs(board_repo) == before


def test_acquire_many_takes_over_an_expired_key(tmp_path: Path, board_repo: Path) -> None:
    _plant_lease(board_repo, "expired", owner="worker-b")
    board = _board(tmp_path, board_repo, "worker-a")

    result = board.acquire_many(["fresh", "expired"], note="revision")

    assert result == claims.ClaimBatchResult(True)
    for key in ("fresh", "expired"):
        lease = board.read(key)
        assert lease["owner"] == "worker-a"
        assert lease["note"] == "revision"
        assert _holds(board, key)


def test_acquire_many_changes_no_ref_when_one_lease_goes_stale_before_the_push(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _plant_lease(board_repo, "contested", owner="worker-b")
    board = _board(tmp_path, board_repo, "worker-a")
    peer = _board(tmp_path, board_repo, "worker-b")
    push = board._cas_push_refs
    observed: dict[str, dict[str, str]] = {}

    def peer_reacquires_first(updates: Sequence[tuple[str, str | None, str]], *, atomic: bool = False):
        # The expired lease passed the ownership check; its owner acquires it
        # again before the push, so exactly one of the two leases is stale.
        assert peer.acquire("contested")
        observed["refs"] = _refs(board_repo)
        return push(updates, atomic=atomic)

    monkeypatch.setattr(board, "_cas_push_refs", peer_reacquires_first)
    result = board.acquire_many(["free", "contested"])

    assert result == claims.ClaimBatchResult(False, ("contested",), "changed concurrently")
    assert _refs(board_repo) == observed["refs"]
    assert claims.CLAIM_REF_PREFIX + "free" not in observed["refs"]
    assert _holds(peer, "contested")


def test_acquire_many_changes_no_ref_when_the_remote_aborts_the_transaction(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    board._ensure_scratch()
    rival = _git("commit-tree", _git("mktree", cwd=board_repo, input_text=""), "-m", "rival", cwd=board_repo)
    contested = claims.CLAIM_REF_PREFIX + "contested"
    # Git runs pre-push after checking every lease against the remote's
    # advertisement, so this rival claim meets the remote's own check inside
    # the ref transaction instead.
    hooks = board.scratch / "hooks"
    hooks.mkdir(exist_ok=True)
    hook = hooks / "pre-push"
    hook.write_text(f'#!/bin/sh\ncat >/dev/null\nexec git --git-dir="{board_repo}" update-ref {contested} {rival}\n')
    hook.chmod(0o755)
    monkeypatch.setenv("GIT_CONFIG_COUNT", "1")
    monkeypatch.setenv("GIT_CONFIG_KEY_0", "core.hooksPath")
    monkeypatch.setenv("GIT_CONFIG_VALUE_0", str(hooks))
    # The board's own calls refuse every repository hook (claims._SAFE_GIT_OPTIONS), which keeps one planted
    # beside its scratch from running with the operator's credentials; here a hook is the fixture that stands
    # in for a rival, so these tests put that refusal aside.
    monkeypatch.setattr(claims, "_SAFE_GIT_OPTIONS", ())

    result = board.acquire_many(["free", "contested"])

    assert result == claims.ClaimBatchResult(False, ("contested",), "changed concurrently")
    assert _refs(board_repo) == {contested: rival}


def test_of_two_overlapping_batches_that_found_their_claims_free_only_the_first_to_push_wins(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # The later batch's atomic push is leased on the shared claim it found
    # free, so it is refused whole: neither its own claim nor the shared one changes.
    first, second = (_board(tmp_path, board_repo, owner) for owner in ("worker-a", "worker-b"))
    push = first._cas_push_refs
    won: list[claims.ClaimBatchResult] = []

    def the_second_pushes_first(updates: Sequence[tuple[str, str | None, str]], *, atomic: bool = False):
        won.append(second.acquire_many(["only-b", "shared"]))
        return push(updates, atomic=atomic)

    monkeypatch.setattr(first, "_cas_push_refs", the_second_pushes_first)

    assert first.acquire_many(["only-a", "shared"]) == claims.ClaimBatchResult(
        False, ("shared",), "changed concurrently"
    )
    assert won == [claims.ClaimBatchResult(True)]
    assert sorted(_refs(board_repo)) == [claims.CLAIM_REF_PREFIX + key for key in ("only-b", "shared")]
    assert first.read("shared")["owner"] == "worker-b"


def test_release_many_deletes_owned_keys_and_treats_absent_keys_as_released(tmp_path: Path, board_repo: Path) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire_many(["first", "second"])

    assert board.release_many(["first", "absent", "second"]) == claims.ClaimBatchResult(True)
    assert _refs(board_repo) == {}
    assert board.release_many(["first", "second"]) == claims.ClaimBatchResult(True)


def test_release_many_releases_nothing_when_one_key_is_foreign(tmp_path: Path, board_repo: Path) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    peer = _board(tmp_path, board_repo, "worker-b")
    assert board.acquire("mine")
    assert peer.acquire("theirs")
    before = _refs(board_repo)

    result = board.release_many(["mine", "theirs"])

    assert result == claims.ClaimBatchResult(False, ("theirs",), "not held by this worker")
    assert _refs(board_repo) == before


def test_release_many_deletes_no_ref_when_one_lease_goes_stale_before_the_push(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire_many(["kept", "stolen"])
    push = board._cas_push_refs
    observed: dict[str, dict[str, str]] = {}

    def peer_steals_first(updates: Sequence[tuple[str, str | None, str]], *, atomic: bool = False):
        _plant_lease(board_repo, "stolen")
        observed["refs"] = _refs(board_repo)
        return push(updates, atomic=atomic)

    monkeypatch.setattr(board, "_cas_push_refs", peer_steals_first)
    result = board.release_many(["kept", "stolen"])

    assert result == claims.ClaimBatchResult(False, ("stolen",), "changed concurrently")
    assert _refs(board_repo) == observed["refs"]
    assert _holds(board, "kept")


@pytest.mark.parametrize("method", ["acquire_many", "release_many"])
def test_batch_names_a_malformed_lease_as_blocking_and_changes_nothing(
    tmp_path: Path, board_repo: Path, method: str
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire("mine")
    _plant_message(board_repo, "broken", "not json")
    before = _refs(board_repo)

    result = getattr(board, method)(["mine", "broken"])

    assert result == claims.ClaimBatchResult(False, ("broken",), "malformed lease")
    assert _refs(board_repo) == before


def test_acquire_many_names_every_blocking_key_in_batch_order(tmp_path: Path, board_repo: Path) -> None:
    peer = _board(tmp_path, board_repo, "worker-b")
    assert peer.acquire("held")
    _plant_message(board_repo, "broken", "not json")
    before = _refs(board_repo)
    board = _board(tmp_path, board_repo, "worker-a")

    result = board.acquire_many(["broken", "free", "held"])

    assert result == claims.ClaimBatchResult(False, ("broken", "held"), "malformed lease or held by another worker")
    assert _refs(board_repo) == before


@pytest.mark.parametrize("method", ["acquire_many", "release_many"])
@pytest.mark.parametrize(
    ("keys", "error", "match"),
    [
        (["first", "second", "first"], ValueError, "duplicate claim key 'first'"),
        ([], ValueError, "at least one claim key is required"),
        (["first", "../escape"], ValueError, "invalid claim key"),
        ("first", TypeError, "not one string"),
    ],
)
def test_batch_methods_reject_bad_keys_before_touching_the_board(
    tmp_path: Path, board_repo: Path, method: str, keys: object, error: type[Exception], match: str
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")

    with pytest.raises(error, match=match):
        getattr(board, method)(keys)

    assert not board.scratch.exists()
    assert _refs(board_repo) == {}


def test_batch_refuses_a_board_without_atomic_push_support(tmp_path: Path, board_repo: Path) -> None:
    with (board_repo / "config").open("a", encoding="utf-8") as config:
        config.write("[receive]\n\tadvertiseAtomic = false\n")
    board = _board(tmp_path, board_repo, "worker-a")

    with pytest.raises(claims.ClaimTransportError, match="does not support atomic pushes"):
        board.acquire_many(["first", "second"])

    assert _refs(board_repo) == {}
    assert board.acquire("first")


def test_single_key_push_is_unchanged_and_batches_push_atomically(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    git = board._git
    pushes: list[list[str]] = []

    def recording_git(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "push":
            pushes.append(args)
        return git(args, **kwargs)

    monkeypatch.setattr(board, "_git", recording_git)
    assert board.acquire("single")
    assert board.acquire_many(["one", "two"])

    single, one, two = (claims.CLAIM_REF_PREFIX + key for key in ("single", "one", "two"))
    refs = _refs(board_repo)
    assert pushes == [
        ["push", "--quiet", "--porcelain", f"--force-with-lease={single}:", board.repo_url, f"{refs[single]}:{single}"],
        [
            "push",
            "--quiet",
            "--porcelain",
            "--atomic",
            f"--force-with-lease={one}:",
            f"--force-with-lease={two}:",
            board.repo_url,
            f"{refs[one]}:{one}",
            f"{refs[two]}:{two}",
        ],
    ]


# Old enough to outlast any grace; it formats as 2023-11-14T22:13:20Z.
_STALE_LOCK_MTIME = 1_700_000_000


def _plant_ref_lock(repo: Path, ref: str, *, modified: float = _STALE_LOCK_MTIME) -> Path:
    """Leave the lock file a Git process that stopped while updating ``ref`` would leave."""
    lock = repo / f"{ref}.lock"
    lock.parent.mkdir(parents=True, exist_ok=True)
    lock.write_text("")
    os.utime(lock, (modified, modified))
    return lock


def _new_board_repo(tmp_path: Path, ref_format: str) -> Path:
    repo = tmp_path / "claims.git"
    init = subprocess.run(
        ["git", "init", "--bare", "--quiet", f"--ref-format={ref_format}", str(repo)], capture_output=True, text=True
    )
    if init.returncode != 0:
        pytest.skip(f"this Git cannot create a {ref_format} repository: {init.stderr.strip()}")
    return repo


def _install_pre_push_hook(board: claims.ClaimBoard, monkeypatch: pytest.MonkeyPatch, command: str) -> None:
    """Run ``command`` after our lease check and before the remote's ref transaction."""
    hooks = board.scratch / "hooks"
    hooks.mkdir(exist_ok=True)
    hook = hooks / "pre-push"
    hook.write_text(f"#!/bin/sh\ncat >/dev/null\nexec {command}\n")
    hook.chmod(0o755)
    monkeypatch.setenv("GIT_CONFIG_COUNT", "1")
    monkeypatch.setenv("GIT_CONFIG_KEY_0", "core.hooksPath")
    monkeypatch.setenv("GIT_CONFIG_VALUE_0", str(hooks))
    # The board's own calls refuse every repository hook (claims._SAFE_GIT_OPTIONS), which keeps one planted
    # beside its scratch from running with the operator's credentials; here a hook is the fixture that stands
    # in for a rival, so these tests put that refusal aside.
    monkeypatch.setattr(claims, "_SAFE_GIT_OPTIONS", ())


@pytest.mark.parametrize(
    ("operation", "locked"),
    [
        (lambda board: board.acquire("free"), "free"),
        (lambda board: board.acquire("held"), "held"),
        (lambda board: board.release("held"), "held"),
        (lambda board: board.acquire_many(["other", "free"]), "free"),
        (lambda board: board.acquire_many(["held", "held-too"]), "held"),
        (lambda board: board.release_many(["held", "held-too"]), "held"),
    ],
    ids=["acquire", "reacquire", "release", "acquire_many", "reacquire_many", "release_many"],
)
def test_a_stale_ref_lock_refuses_the_update_names_its_file_and_stays(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, operation, locked: str
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire_many(["held", "held-too"])
    lock = _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + locked)
    before = _refs(board_repo)

    with pytest.raises(claims.ClaimRefLockedError) as raised:
        operation(board)

    assert str(raised.value) == (
        f"Git lock file {lock.resolve()} (modified 2023-11-14T22:13:20Z) blocks updates of "
        f"{claims.CLAIM_REF_PREFIX}{locked}. Git leaves a lock file behind when a process stops while "
        "updating a ref; if no Git process is using the claim board, delete it and retry"
    )
    assert [found.path for found in raised.value.locks] == [lock.resolve()]
    assert lock.exists()
    assert _refs(board_repo) == before


def test_once_the_operator_deletes_a_stale_ref_lock_the_claim_proceeds(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    board = _board(tmp_path, board_repo, "worker-a")
    lock = _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + "node")
    with pytest.raises(claims.ClaimRefLockedError):
        board.acquire("node")
    assert board.read("node") is None

    lock.unlink()

    assert board.acquire("node")
    assert _holds(board, "node")


@pytest.mark.parametrize("change", ["create", "update", "delete", "delete-packed", "batch"])
def test_a_lock_released_within_the_grace_is_a_lost_race(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, change: str
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 60.0)
    board = _board(tmp_path, board_repo, "worker-a")
    if change != "create":
        assert board.acquire_many(["other", "node"])
    before = _refs(board_repo)
    lock = _plant_ref_lock(board_repo, "packed-refs" if change == "delete-packed" else claims.CLAIM_REF_PREFIX + "node")
    existing_locks = claims.ClaimBoard._existing_locks
    seen: list[list[claims.ClaimRefLock]] = []

    def peer_push_finishes(paths: dict[Path, str]) -> list[claims.ClaimRefLock]:
        # The peer whose update held the lock when our push failed lets go
        # after the first look.
        seen.append(existing_locks(paths))
        lock.unlink(missing_ok=True)
        return seen[-1]

    monkeypatch.setattr(claims.ClaimBoard, "_existing_locks", staticmethod(peer_push_finishes))

    if change in {"create", "update"}:
        assert not board.acquire("node")
    elif change == "batch":
        assert board.acquire_many(["other", "node"]) == claims.ClaimBatchResult(
            False, ("node",), "changed concurrently"
        )
    else:
        assert not board.release("node")
    assert [[found.path for found in locks] for locks in seen] == [[lock.resolve()], []]
    assert _refs(board_repo) == before


@pytest.mark.parametrize("change", ["update", "delete", "delete-packed"])
def test_a_lock_gone_before_the_first_look_is_a_lost_race(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, change: str
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire("node")
    before = _refs(board_repo)
    lock = _plant_ref_lock(board_repo, "packed-refs" if change == "delete-packed" else claims.CLAIM_REF_PREFIX + "node")
    ref_store = board._ref_store

    def peer_push_finishes() -> Path | None:
        # The peer lets go between Git's refusal and the board's first look.
        lock.unlink(missing_ok=True)
        return ref_store()

    monkeypatch.setattr(board, "_ref_store", peer_push_finishes)

    assert not (board.acquire("node") if change == "update" else board.release("node"))
    assert _refs(board_repo) == before


@pytest.mark.parametrize(
    ("visible", "old", "lost"),
    [(True, None, True), (True, "1" * 40, True), (False, None, True), (False, "1" * 40, False)],
    ids=["visible-create", "visible-update", "unseen-create", "unseen-update"],
)
def test_reference_already_exists_is_a_lost_race_unless_an_unseen_lock_may_explain_it(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, visible: bool, old: str | None, lost: bool
) -> None:
    # Git 2.53's whole refusal, whether a lost race or a lock file caused it.
    board = _board(tmp_path, board_repo, "worker-a")
    ref = claims.CLAIM_REF_PREFIX + "node"
    new = "2" * 40
    git = board._git

    def refused_push(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] != "push":
            return git(args, **kwargs)
        out = f"To board\n!\t{new}:{ref}\t[remote rejected] (reference already exists)\nDone\n"
        return subprocess.CompletedProcess(["git", *args], 1, out, "error: failed to push some refs to 'board'\n")

    monkeypatch.setattr(board, "_git", refused_push)
    if not visible:
        monkeypatch.setattr(board, "_ref_store", lambda: None)

    if lost:
        assert board._cas_push_refs([("node", old, new)]) == claims.ClaimBatchResult(
            False, ("node",), "changed concurrently"
        )
    else:
        with pytest.raises(claims.ClaimTransportError, match="reference already exists"):
            board._cas_push_refs([("node", old, new)])


@pytest.mark.parametrize("change", ["create", "update", "delete"])
def test_a_lost_race_is_refused_rather_than_an_error(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch, change: str
) -> None:
    # Git 2.53 words each of these losses differently from Git 2.50. As in the
    # atomic test above, the rival change passes our lease check and meets the
    # remote's own check inside the ref transaction.
    board = _board(tmp_path, board_repo, "worker-a")
    board._ensure_scratch()
    ref = claims.CLAIM_REF_PREFIX + "node"
    if change != "create":
        assert board.acquire("node")
    rival = _git("commit-tree", _git("mktree", cwd=board_repo, input_text=""), "-m", "rival", cwd=board_repo)

    if change == "delete":
        _install_pre_push_hook(board, monkeypatch, f'git --git-dir="{board_repo}" update-ref -d {ref}')
        assert not board.release("node")
        assert _refs(board_repo) == {}
    else:
        _install_pre_push_hook(board, monkeypatch, f'git --git-dir="{board_repo}" update-ref {ref} {rival}')
        assert not board.acquire("node")
        assert _refs(board_repo) == {ref: rival}


def test_a_packed_refs_lock_blocks_releasing_claims(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire("node")
    before = _refs(board_repo)
    lock = _plant_ref_lock(board_repo, "packed-refs")

    with pytest.raises(claims.ClaimRefLockedError, match="blocks releasing claims"):
        board.release("node")

    assert lock.exists()
    assert _refs(board_repo) == before


def test_a_stale_reftable_lock_blocks_every_claim_update(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    repo = _new_board_repo(tmp_path, "reftable")
    board = _board(tmp_path, repo, "worker-a")
    assert board.acquire("held")
    before = _refs(repo)
    lock = _plant_ref_lock(repo, "reftable/tables.list")

    for operation in (
        lambda: board.acquire("free"),
        lambda: board.acquire("held"),
        lambda: board.release("held"),
    ):
        with pytest.raises(claims.ClaimRefLockedError, match="blocks every claim update"):
            operation()

    assert [(found.path, found.ref) for found in board.ref_locks()] == [(lock.resolve(), "reftable")]
    assert lock.exists()
    assert _refs(repo) == before


def test_a_stale_ref_lock_never_lets_a_takeover_replace_a_lease(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    monkeypatch.setattr(claims.time, "time", lambda: 1_000.0)
    _plant_lease(board_repo, "expired")
    _plant_lease(board_repo, "live", expires_at=2_000.0)
    before = _refs(board_repo)
    for key in ("expired", "live"):
        _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + key)
    board = _board(tmp_path, board_repo, "worker-a")

    assert not board.acquire("live")
    with pytest.raises(claims.ClaimRefLockedError):
        board.acquire("expired")

    assert _refs(board_repo) == before


def test_a_remote_board_neither_names_nor_deletes_a_lock_file(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    assert _board(tmp_path, board_repo, "worker-a").acquire("held")
    remote = claims.ClaimBoard(board_repo.as_uri(), "worker-a", tmp_path / "scratch-remote")
    # Over a network transport the board's files are not visible.
    monkeypatch.setattr(remote, "_ref_store", lambda: None)
    locks = [_plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + key) for key in ("held", "free")]
    before = _refs(board_repo)

    for operation in (
        lambda: remote.acquire("free"),
        lambda: remote.acquire("held"),
        lambda: remote.release("held"),
    ):
        # Git's own error or a lost race, depending on the Git version.
        try:
            outcome = operation()
        except claims.ClaimTransportError as error:
            assert not isinstance(error, claims.ClaimRefLockedError)
        else:
            assert outcome is False

    assert all(lock.exists() for lock in locks)
    assert _refs(board_repo) == before


@pytest.mark.parametrize(
    "board_name",
    ["claims.git", "cl\u00e2ims.git ", "claims #1?.git"],
    ids=["plain", "non-ascii-trailing-space", "hash-and-question-mark"],
)
def test_a_file_url_or_unusual_path_board_names_its_stale_lock(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, board_name: str
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    repo = tmp_path / board_name
    _git("init", "--bare", "--quiet", str(repo))
    lock = _plant_ref_lock(repo, claims.CLAIM_REF_PREFIX + "node")

    url_path = repo.as_uri()[len("file://") :]
    # Git ignores a file URL's host, decodes it, keeps "?" and "#", drops
    # trailing slashes and finds a board named without ".git".
    locations = [
        repo,
        f"file://{url_path}",
        f"file://localhost{url_path}",
        f"file://elsewhere{url_path}",
        f"file://{repo.as_posix()}",
        f"file://{url_path}/",
    ]
    if board_name.endswith(".git"):
        locations += [str(repo)[: -len(".git")], f"file://{url_path[: -len('.git')]}/"]
    for location in locations:
        board = claims.ClaimBoard(location, "worker-a", tmp_path / "scratch")
        with pytest.raises(claims.ClaimRefLockedError, match="blocks updates of"):
            board.acquire("node")
        assert [found.path for found in board.ref_locks()] == [lock.resolve()]
    assert lock.exists()


def test_an_inherited_git_common_dir_does_not_hide_a_stale_lock(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    other = tmp_path / "other.git"
    _git("init", "--bare", "--quiet", str(other))
    _plant_ref_lock(other, claims.CLAIM_REF_PREFIX + "node")
    lock = _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + "node")
    board = _board(tmp_path, board_repo, "worker-a")
    board._ensure_scratch()
    # An inherited variable, as inside a Git hook, must not redirect the lock
    # lookup. GIT_DIR cannot, since the lookup names --git-dir itself.
    monkeypatch.setenv("GIT_COMMON_DIR", str(other))

    with pytest.raises(claims.ClaimRefLockedError) as raised:
        board.acquire("node")

    assert [found.path for found in raised.value.locks] == [lock.resolve()]
    assert [found.path for found in board.ref_locks()] == [lock.resolve()]


def test_a_hook_refusal_stays_an_error_even_if_a_lock_came_and_went(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 60.0)
    board = _board(tmp_path, board_repo, "worker-a")
    assert board.acquire("node")
    lock = _plant_ref_lock(board_repo, "packed-refs")
    existing_locks = claims.ClaimBoard._existing_locks

    def peer_lets_go(paths: dict[Path, str]) -> list[claims.ClaimRefLock]:
        found = existing_locks(paths)
        lock.unlink(missing_ok=True)
        return found

    monkeypatch.setattr(claims.ClaimBoard, "_existing_locks", staticmethod(peer_lets_go))
    git = board._git
    ref = claims.CLAIM_REF_PREFIX + "node"

    def declined_push(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] != "push":
            return git(args, **kwargs)
        # The hook's own words mention a lock and an existing reference.
        err = (
            "remote: fatal: Unable to create '/srv/mirror/.git/index.lock': File exists.\n"
            "remote: the mirror says: reference already exists\n"
            "error: failed to push some refs to 'board'\n"
        )
        out = f"To board\n!\t:{ref}\t[remote rejected] (pre-receive hook declined)\nDone\n"
        return subprocess.CompletedProcess(["git", *args], 1, out, err)

    monkeypatch.setattr(board, "_git", declined_push)

    with pytest.raises(claims.ClaimTransportError, match="pre-receive hook declined") as raised:
        board.release("node")
    assert not isinstance(raised.value, claims.ClaimRefLockedError)


def test_a_claim_is_taken_when_the_boards_hook_prints_a_byte_that_is_not_utf8(tmp_path: Path, board_repo: Path) -> None:
    # Before, reading the hook's words failed the acquire after its push went through.
    hook = board_repo / "hooks" / "pre-receive"
    hook.parent.mkdir(parents=True, exist_ok=True)  # a git whose `init` copies no templates makes no hooks/
    hook.write_bytes(b"#!/bin/sh\ncat >/dev/null\nprintf 'caf\\377 accepted\\n' >&2\n")
    hook.chmod(0o755)
    board = _board(tmp_path, board_repo, "worker-a")

    assert board.acquire("node")
    assert _holds(board, "node")


def test_a_refused_push_names_a_byte_of_its_output_that_is_not_utf8(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    git = board._git

    def declined_push(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] != "push":
            return git(args, **kwargs)
        # Git's output reads a byte that is not UTF-8 as a surrogate.
        return subprocess.CompletedProcess(["git", *args], 1, "", "remote: caf\udcff is closed\n")

    monkeypatch.setattr(board, "_git", declined_push)

    with pytest.raises(claims.ClaimTransportError) as raised:
        board.acquire("node")
    assert str(raised.value) == "claim CAS push failed: remote: caf\\xff is closed"


def test_reference_already_exists_on_an_unseen_board_is_an_error_for_a_batch_with_an_update(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _board(tmp_path, board_repo, "worker-a")
    monkeypatch.setattr(board, "_ref_store", lambda: None)
    new = "2" * 40
    created, updated = (claims.CLAIM_REF_PREFIX + key for key in ("created", "updated"))
    git = board._git

    def refused_push(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] != "push":
            return git(args, **kwargs)
        out = (
            f"To board\n!\t{new}:{created}\t[remote rejected] (atomic transaction failed)\n"
            f"!\t{new}:{updated}\t[remote rejected] (reference already exists)\nDone\n"
        )
        return subprocess.CompletedProcess(["git", *args], 1, out, "error: failed to push some refs to 'board'\n")

    monkeypatch.setattr(board, "_git", refused_push)

    with pytest.raises(claims.ClaimTransportError, match="reference already exists"):
        board._cas_push_refs([("created", None, new), ("updated", "1" * 40, new)], atomic=True)


def test_a_packed_refs_lock_leaves_a_lost_create_race_a_refusal(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    board = _board(tmp_path, board_repo, "worker-a")
    board._ensure_scratch()
    lock = _plant_ref_lock(board_repo, "packed-refs")
    rival = _git("commit-tree", _git("mktree", cwd=board_repo, input_text=""), "-m", "rival", cwd=board_repo)
    ref = claims.CLAIM_REF_PREFIX + "node"
    _install_pre_push_hook(board, monkeypatch, f'git --git-dir="{board_repo}" update-ref {ref} {rival}')

    # packed-refs.lock blocks only deletions, so a lost race to create stays one.
    assert not board.acquire("node")
    assert _refs(board_repo) == {ref: rival}
    assert lock.exists()


def test_a_bad_gitfile_ends_the_board_lookup_as_it_ends_git_s(tmp_path: Path) -> None:
    named = tmp_path / "board"
    named.write_text("gitdir: /nonexistent\n")
    beside = tmp_path / "board.git"
    _git("init", "--bare", "--quiet", str(beside))
    _plant_ref_lock(beside, claims.CLAIM_REF_PREFIX + "node")
    board = claims.ClaimBoard(named, "worker-a", tmp_path / "scratch")

    # Git stops at the bad gitfile instead of trying board.git.
    assert board._ref_store() is None
    assert board.ref_locks() == []


def test_a_file_url_is_decoded_before_its_host_is_dropped(tmp_path: Path) -> None:
    decoy = tmp_path / "c.git"
    real = tmp_path / f"sub{tmp_path}" / "c.git"
    for repo in (decoy, real):
        _git("init", "--bare", "--quiet", str(repo))
        _plant_ref_lock(repo, claims.CLAIM_REF_PREFIX + "node")
    # Escaped slashes in the host part become part of the path Git pushes to.
    url = "file://" + urllib.parse.quote(f"/{tmp_path}/sub", safe="") + f"{tmp_path}/c.git"
    board = claims.ClaimBoard(url, "worker-a", tmp_path / "scratch")

    assert [found.path for found in board.ref_locks()] == [(real / f"{claims.CLAIM_REF_PREFIX}node.lock").resolve()]


def test_ref_locks_lists_the_lock_files_that_can_block_claims(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 3_600.0)
    board = _board(tmp_path, board_repo, "worker-a")
    valid = _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + "author/node")
    malformed = _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + "bad..key")
    packed = _plant_ref_lock(board_repo, "packed-refs")
    # A lock younger than the grace may still belong to a push in progress;
    # one dated ahead of the clock does not.
    _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + "author/fresh", modified=time.time())
    future = _plant_ref_lock(board_repo, claims.CLAIM_REF_PREFIX + "author/future", modified=time.time() + 7_200)
    (board_repo / claims.CLAIM_REF_PREFIX / "directory.lock").mkdir()
    _plant_ref_lock(board_repo, "refs/heads/main")

    assert [(lock.path, lock.ref) for lock in board.ref_locks()] == [
        (packed.resolve(), "packed-refs"),
        (future.resolve(), claims.CLAIM_REF_PREFIX + "author/future"),
        (valid.resolve(), claims.CLAIM_REF_PREFIX + "author/node"),
        (malformed.resolve(), claims.CLAIM_REF_PREFIX + "bad..key"),
    ]
    assert board.acquire("author/other")
    # Git reads "file:/path" as SSH to a host named "file".
    for remote in ("https://example.invalid/claims.git", f"file:{board_repo}"):
        assert claims.ClaimBoard(remote, "worker-a", tmp_path / "remote").ref_locks() == []


def _alias(name: str, command: str) -> list[str]:
    """Git arguments that run ``command`` through sh as git alias ``name``."""
    return ["-c", f"alias.{name}=!{command}", name]


def _scratch_board(tmp_path: Path) -> claims.ClaimBoard:
    board = claims.ClaimBoard(tmp_path / "unused.git", "worker", tmp_path / "scratch")
    board._ensure_scratch()
    return board


def _assert_gone(pid: int) -> None:
    gone_by = time.monotonic() + 5
    while time.monotonic() < gone_by:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return
        time.sleep(0.05)
    pytest.fail(f"process {pid} that git started is still running")


def test_git_runs_without_terminal_prompts(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)

    assert board._git(_alias("env", "printenv GIT_TERMINAL_PROMPT")).stdout.strip() == "0"


@pytest.mark.skipif(os.name != "posix", reason="controlling terminals are POSIX")
def test_git_runs_without_a_controlling_terminal(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)

    probe = _alias("tty", "(exec 3</dev/tty) 2>/dev/null && echo tty || echo none")
    assert board._git(probe, isolated=True).stdout.strip() == "none"


def test_git_reads_no_input_it_was_not_given(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)

    assert board._git(_alias("read", "cat"), deadline=time.monotonic() + 10).stdout == ""


def test_git_stops_at_the_deadline_and_names_the_step(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)
    started = time.monotonic()

    with pytest.raises(claims.ClaimTimeoutError) as timed_out:
        board._git(_alias("hang", "sleep 30"), deadline=started + 0.5, step="hanging")

    assert timed_out.value.step == "hanging"
    assert str(timed_out.value) == "ran out of time while hanging"
    assert time.monotonic() - started < 10


def test_git_does_not_start_once_the_deadline_has_passed(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)
    marker = tmp_path / "ran"

    with pytest.raises(claims.ClaimTimeoutError):
        board._git(_alias("touch", f"touch '{marker}'"), deadline=time.monotonic() - 1, step="late")

    assert not marker.exists()


def test_git_reports_its_own_time_limit_as_a_transport_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _scratch_board(tmp_path)
    monkeypatch.setattr(claims, "_GIT_CALL_TIMEOUT_S", 0.5)

    with pytest.raises(claims.ClaimTransportError) as failed:
        board._git(_alias("hang", "sleep 30"))

    assert not isinstance(failed.value, claims.ClaimTimeoutError)


def test_git_lets_a_caller_deadline_outlast_its_own_time_limit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    board = _scratch_board(tmp_path)
    monkeypatch.setattr(claims, "_GIT_CALL_TIMEOUT_S", 0.5)
    started = time.monotonic()

    with pytest.raises(claims.ClaimTimeoutError) as timed_out:
        board._git(_alias("hang", "sleep 30"), deadline=started + 1.5, step="hanging")

    assert timed_out.value.step == "hanging"
    assert time.monotonic() - started >= 1.4


@pytest.mark.skipif(os.name != "posix", reason="process groups are POSIX")
def test_git_kills_what_it_started_when_it_times_out(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)
    pid_file = tmp_path / "pid"

    with pytest.raises(claims.ClaimTimeoutError):
        board._git(
            _alias("spawn", f"sleep 30 & echo $! > '{pid_file}'; wait"),
            deadline=time.monotonic() + 1,
            step="spawning",
            isolated=True,
        )

    _assert_gone(int(pid_file.read_text()))


def test_git_names_a_slow_step_once(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    board = _scratch_board(tmp_path)
    monkeypatch.setattr(claims, "_PROGRESS_AFTER_S", 0.2)
    steps: list[str] = []

    board._git(_alias("slow", "sleep 1"), step="sleeping", progress=steps.append)

    assert steps == ["sleeping"]


def test_git_sends_its_input_once_to_a_slow_step(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    board = _scratch_board(tmp_path)
    monkeypatch.setattr(claims, "_PROGRESS_AFTER_S", 0.2)

    echoed = board._git(_alias("echo", "sleep 1; cat"), input_text="once\n", progress=lambda step: None)

    assert echoed.stdout == "once\n"


def test_git_sends_a_slow_step_more_input_than_a_pipe_holds(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Before Python 3.13, a communicate call after one that timed out sent none
    # of the input left, so a slow step whose input outgrew the pipe never ended.
    board = _scratch_board(tmp_path)
    monkeypatch.setattr(claims, "_PROGRESS_AFTER_S", 0.2)

    counted = board._git(
        _alias("count", "sleep 1; wc -c"),
        input_bytes=b"x" * 200_000,
        deadline=time.monotonic() + 60,
        progress=lambda step: None,
    )

    assert counted.stdout.strip() == b"200000"


class _TimedOutOnce:
    """A process whose first wait times out, recording each wait's timeout."""

    stdin = None

    def __init__(self) -> None:
        self.timeouts: list[float] = []

    def communicate(self, input: object = None, timeout: float | None = None) -> tuple[str, str]:
        self.timeouts.append(timeout)
        if len(self.timeouts) == 1:
            raise subprocess.TimeoutExpired("git", timeout)
        return "", ""


@pytest.mark.parametrize(
    ("limit", "waits"),
    [
        (claims._PROGRESS_AFTER_S + 3.0, [claims._PROGRESS_AFTER_S, 3.0]),
        (3e6, [claims._PROGRESS_AFTER_S, claims._LONGEST_WAIT_S - claims._PROGRESS_AFTER_S]),
    ],
    ids=["deadline", "longest-wait"],
)
def test_a_slow_step_waits_out_only_the_rest_of_its_limit(limit: float, waits: list[float]) -> None:
    # poll() refuses a wait past about 24.8 days, which a --timeout may ask for.
    process = _TimedOutOnce()
    steps: list[str] = []

    claims._communicate(process, None, limit, "fetching", steps.append)

    assert process.timeouts == pytest.approx(waits) and steps == ["fetching"]


def test_list_takes_a_timeout_longer_than_one_wait_may_be(tmp_path: Path, board_repo: Path) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a"])

    assert [lease["_key"] for lease in _board(tmp_path, board_repo, "worker-b").list(timeout=3e6)] == ["a"]


@pytest.mark.skipif(os.name != "posix", reason="process groups are POSIX")
def test_git_kills_its_command_when_progress_raises(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    board = _scratch_board(tmp_path)
    # Long enough for sh to write the pid file before the callback runs.
    monkeypatch.setattr(claims, "_PROGRESS_AFTER_S", 0.5)
    pid_file = tmp_path / "pid"

    def broken(step: str) -> None:
        raise BrokenPipeError("stderr closed")

    with pytest.raises(BrokenPipeError):
        board._git(_alias("spawn", f"sleep 30 & echo $! > '{pid_file}'; wait"), progress=broken, isolated=True)

    _assert_gone(int(pid_file.read_text()))


@pytest.fixture
def hanging_board(monkeypatch: pytest.MonkeyPatch) -> str:
    """A board URL whose transport never answers."""
    monkeypatch.setenv("GIT_CONFIG_COUNT", "1")
    monkeypatch.setenv("GIT_CONFIG_KEY_0", "protocol.ext.allow")
    monkeypatch.setenv("GIT_CONFIG_VALUE_0", "always")
    return "ext::sleep 30"


def test_list_stops_at_its_timeout_and_names_the_step(tmp_path: Path, hanging_board: str) -> None:
    reader = claims.ClaimBoard(hanging_board, "worker-b", tmp_path / "scratch")
    started = time.monotonic()

    with pytest.raises(claims.ClaimTimeoutError) as timed_out:
        reader.list(timeout=1)

    assert timed_out.value.step == "fetching the claim board"
    assert time.monotonic() - started < 10
    assert _git("for-each-ref", "refs/autoform-list/", cwd=tmp_path / "scratch") == ""


def test_list_deletes_its_refs_after_a_timeout_later_in_the_listing(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git

    def times_out_reading_leases(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "cat-file":
            raise claims.ClaimTimeoutError(str(kwargs["step"]))
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", times_out_reading_leases)
    with pytest.raises(claims.ClaimTimeoutError) as timed_out:
        reader.list(timeout=60)

    assert timed_out.value.step == "reading 1 leases"
    assert _git("for-each-ref", "refs/autoform-list/", cwd=tmp_path / "scratch-worker-b") == ""


def test_list_gives_every_git_command_its_deadline_except_cleanup(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    deadlines: dict[str, object] = {}

    def recording_git(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        deadlines[args[0]] = kwargs.get("deadline")
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", recording_git)
    reader.list(timeout=60)

    assert deadlines.pop("update-ref") is None
    assert deadlines and all(isinstance(deadline, float) for deadline in deadlines.values())


def test_list_names_no_step_when_every_step_is_fast(tmp_path: Path, board_repo: Path) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    steps: list[str] = []

    assert [lease["_key"] for lease in _board(tmp_path, board_repo, "worker-b").list(progress=steps.append)] == ["a"]
    assert steps == []


@pytest.mark.parametrize("timeout", [0, -1, float("nan"), float("inf"), True])
def test_list_refuses_a_timeout_that_is_not_a_positive_finite_number(
    tmp_path: Path, board_repo: Path, timeout: float
) -> None:
    with pytest.raises(ValueError, match="timeout"):
        _board(tmp_path, board_repo, "worker-b").list(timeout=timeout)


def test_list_reports_contention_when_every_fetch_is_refused_because_refs_moved(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    fetches: list[list[str]] = []

    def always_refused(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "fetch":
            fetches.append(args)
            return subprocess.CompletedProcess(
                ["git", *args], 128, "", "fatal: remote error: upload-pack: not our ref 1234\n"
            )
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", always_refused)
    with pytest.raises(claims.ClaimContentionError, match="not our ref"):
        reader.list()
    assert len(fetches) == 3


def _counting(reader: claims.ClaimBoard, monkeypatch: pytest.MonkeyPatch) -> list[tuple[list[str], dict[str, object]]]:
    git = reader._git
    calls: list[tuple[list[str], dict[str, object]]] = []

    def counting_git(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        calls.append((args, kwargs))
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", counting_git)
    return calls


def test_list_of_targets_returns_only_their_leases_as_a_full_listing_does(
    tmp_path: Path, board_repo: Path
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b", "c"])
    reader = _board(tmp_path, board_repo, "worker-b")

    full = {lease["_key"]: lease for lease in reader.list()}
    targeted = reader.list(["c", "a", "absent"])

    assert [lease["_key"] for lease in targeted] == ["a", "c"]
    assert targeted == [full["a"], full["c"]]


def test_list_of_absent_targets_is_empty_without_fetching(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    calls = _counting(reader, monkeypatch)

    assert reader.list(["absent"]) == []
    assert not any(args[0] == "fetch" for args, _ in calls)


def test_list_of_targets_fetches_only_their_refs_whatever_the_board_size(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    counts = []
    for size in (1, 30):
        repo = tmp_path / f"board-{size}.git"
        _git("init", "--bare", "--quiet", str(repo))
        owner = claims.ClaimBoard(repo, "worker-a", tmp_path / f"owner-{size}")
        assert owner.acquire_many([f"k{index}" for index in range(size)])
        reader = claims.ClaimBoard(repo, "worker-b", tmp_path / f"reader-{size}")
        calls = _counting(reader, monkeypatch)

        assert [lease["_key"] for lease in reader.list(["k0"])] == ["k0"]
        fetches = [kwargs for args, kwargs in calls if args[0] == "fetch"]
        assert len(fetches) == 1
        [refspec] = [line for line in str(fetches[0]["input_text"]).splitlines() if not line.startswith("^")]
        assert refspec.startswith(f"+{claims.CLAIM_REF_PREFIX}k0:")
        assert not any(f"{claims.CLAIM_REF_PREFIX}*" in args for args, _ in calls)
        counts.append(len(calls))

    assert counts[0] == counts[1]


def test_list_of_targets_ignores_a_peer_reacquiring_another_claim(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b"])
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    fetches = 0

    def reacquire_b_after_each_git_command(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        nonlocal fetches
        fetches += args[0] == "fetch"
        proc = git(args, **kwargs)
        assert owner.acquire("b")
        return proc

    monkeypatch.setattr(reader, "_git", reacquire_b_after_each_git_command)

    assert [lease["_key"] for lease in reader.list(["a"])] == ["a"]
    assert fetches == 1


def test_list_of_targets_names_only_the_targets_again_when_one_is_released_meanwhile(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire_many(["a", "b"])
    reader = _board(tmp_path, board_repo, "worker-b")
    git = reader._git
    calls: list[list[str]] = []

    def release_b_before_the_first_fetch(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if args[0] == "fetch" and not any(call[0] == "fetch" for call in calls):
            assert owner.release("b")
        calls.append(args)
        return git(args, **kwargs)

    monkeypatch.setattr(reader, "_git", release_b_before_the_first_fetch)

    assert [lease["_key"] for lease in reader.list(["a", "b"])] == ["a"]
    assert sum(call[0] == "fetch" for call in calls) == 2
    assert not any(f"{claims.CLAIM_REF_PREFIX}*" in call for call in calls)


def test_list_of_targets_reports_a_malformed_target_as_an_entry(tmp_path: Path, board_repo: Path) -> None:
    blob = _git("hash-object", "-w", "--stdin", cwd=board_repo, input_text="not a lease")
    _git("update-ref", f"{claims.CLAIM_REF_PREFIX}m", blob, cwd=board_repo)

    [lease] = _board(tmp_path, board_repo, "worker-b").list(["m"])

    assert lease["_key"] == "m"
    assert lease["_malformed"] is True


@pytest.mark.parametrize("ignorecase", ["true", "false"])
def test_list_of_targets_lists_keys_that_differ_only_in_case_on_any_filesystem(
    tmp_path: Path, board_repo: Path, ignorecase: str
) -> None:
    # A case-sensitive board can hold both refs; a case-insensitive scratch cannot store them under their names.
    oids = _plant_packed_leases(board_repo, ["lean/Foo", "lean/foo"])
    reader = _board(tmp_path, board_repo, "worker-b")
    reader._ensure_scratch()
    reader._git(["config", "core.ignorecase", ignorecase])

    listed = reader.list(["lean/Foo", "lean/foo"])

    assert [(item["_key"], item["_oid"], item["_malformed"]) for item in listed] == [
        ("lean/Foo", oids["lean/Foo"], False),
        ("lean/foo", oids["lean/foo"], False),
    ]


def test_list_of_targets_refuses_invalid_targets_before_running_git(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    reader = _board(tmp_path, board_repo, "worker-b")
    calls = _counting(reader, monkeypatch)

    with pytest.raises(ValueError, match="duplicate"):
        reader.list(["a", "a"])
    with pytest.raises(ValueError, match="at least one"):
        reader.list([])
    with pytest.raises(ValueError, match="invalid claim key"):
        reader.list(["../x"])
    with pytest.raises(TypeError):
        reader.list("a")
    assert calls == []


def test_list_of_targets_stops_at_its_timeout_while_naming_them(tmp_path: Path, hanging_board: str) -> None:
    reader = claims.ClaimBoard(hanging_board, "worker-b", tmp_path / "scratch")

    with pytest.raises(claims.ClaimTimeoutError) as timed_out:
        reader.list(["a"], timeout=1)

    assert timed_out.value.step == "naming the claim refs"


@pytest.mark.skipif(os.name != "posix", reason="process groups and these signals are POSIX")
@pytest.mark.parametrize("name", ["SIGTERM", "SIGHUP", "SIGQUIT"])
def test_git_ends_with_its_caller_when_the_caller_is_terminated(tmp_path: Path, name: str) -> None:
    signum = getattr(signal, name)
    pid_file = tmp_path / "pid"
    script = (
        "import pathlib, resource, signal\n"
        "from autoform_cli import claims\n"
        # Start from a terminal's disposition even when pytest runs under nohup or in the background.
        f"signal.signal(signal.{name}, signal.SIG_DFL)\n"
        # SIGQUIT's default action dumps core; the caller leaves no core file behind.
        "resource.setrlimit(resource.RLIMIT_CORE, (0, 0))\n"
        f"board = claims.ClaimBoard(pathlib.Path({str(tmp_path / 'unused.git')!r}), 'w', "
        f"pathlib.Path({str(tmp_path / 'scratch')!r}))\n"
        "board._ensure_scratch()\n"
        f"board._git({_alias('spawn', f'sleep 30 & echo $! > {pid_file}; wait')!r}, isolated=True)\n"
    )
    caller = subprocess.Popen([sys.executable, "-c", script], cwd=Path(claims.__file__).parents[1])
    started_by = time.monotonic() + 10
    while not (pid_file.exists() and pid_file.read_text().strip()):
        assert time.monotonic() < started_by, "git never started its command"
        time.sleep(0.05)

    caller.send_signal(signum)

    assert caller.wait(timeout=10) == -signum
    _assert_gone(int(pid_file.read_text()))


@pytest.mark.skipif(os.name != "posix", reason="Windows deletes no listing's refs")
def test_a_listing_deletes_the_refs_a_stopped_listing_left_and_keeps_a_running_ones(
    tmp_path: Path, board_repo: Path
) -> None:
    oid = _plant_lease(board_repo, "a")
    scratch = tmp_path / "scratch"
    fetched = tmp_path / "fetched"
    # Another listing on the same scratch, waiting after its fetch.
    script = (
        "import pathlib, time\n"
        "from autoform_cli import claims\n"
        "def wait(self, listed, git):\n"
        f"    pathlib.Path({str(fetched)!r}).touch()\n"
        "    time.sleep(60)\n"
        "claims.ClaimBoard._read_listed = wait\n"
        f"claims.ClaimBoard(pathlib.Path({str(board_repo)!r}), 'w', pathlib.Path({str(scratch)!r})).list()\n"
    )
    running = subprocess.Popen([sys.executable, "-c", script], cwd=Path(claims.__file__).parents[1])
    try:
        started_by = time.monotonic() + 30
        while not fetched.exists():
            assert running.poll() is None, "the other listing ended"
            assert time.monotonic() < started_by, "the other listing never fetched"
            time.sleep(0.05)
        reader = claims.ClaimBoard(board_repo, "worker-b", scratch)
        host = claims._this_host()

        assert [lease["_key"] for lease in reader.list()] == ["a"]
        [ref] = _git("for-each-ref", "--format=%(refname)", claims._LIST_REF_PREFIX, cwd=scratch).split()
        assert ref.startswith(f"{claims._LIST_REF_PREFIX}{host}-{running.pid}-") and ref.endswith("/a")
        # Stopped by a signal, it never deletes its refs.
        running.terminate()
        running.wait(timeout=10)
        # Another host's listing and an older version's, whose process this host cannot test.
        kept = [f"{claims._LIST_REF_PREFIX}{int(host, 16) ^ 1:08x}-{running.pid}-{'0' * 32}/a"]
        kept.append(f"{claims._LIST_REF_PREFIX}{'0' * 32}/a")
        for ref in kept:
            _git("update-ref", ref, oid, cwd=scratch)

        assert [lease["_key"] for lease in reader.list()] == ["a"]
        assert _git("for-each-ref", "--format=%(refname)", claims._LIST_REF_PREFIX, cwd=scratch).split() == sorted(kept)
    finally:
        running.kill()
        running.wait(timeout=10)


def _gone_pid() -> int:
    """The process ID of a process that has ended, as a stopped listing's."""
    ended = subprocess.Popen([sys.executable, "-c", ""])
    ended.wait()
    return ended.pid


def _listing_refs(scratch: Path) -> list[str]:
    refs = _git("for-each-ref", "--format=%(refname)", claims._LIST_REF_PREFIX, cwd=scratch)
    return [ref for ref in refs.split("\n") if ref]


@pytest.mark.skipif(os.name != "posix", reason="Windows deletes no listing's refs")
def test_a_listing_deletes_stopped_namespaces_but_a_ref_beside_its_own_lock_file(
    tmp_path: Path, board_repo: Path
) -> None:
    _plant_lease(board_repo, "a")
    reader = _board(tmp_path, board_repo, "worker-b")
    reader._ensure_scratch()
    oid = _git("hash-object", "-w", "--stdin", cwd=reader.scratch, input_text="fetched\n").strip()
    pid, host = _gone_pid(), claims._this_host()
    held, locked = (f"{claims._LIST_REF_PREFIX}{host}-{pid}-{digit * 32}/author/" for digit in "01")
    # Keys in folders, as the CLI's are. A name holding U+2028 beside `a` is
    # one more ref to delete, not a second deletion of `a`.
    for ref in (f"{held}a", f"{held}a\u2028x", f"{locked}a", f"{locked}b"):
        _git("update-ref", ref, oid, cwd=reader.scratch)
    # A deletion that stopped midway leaves the ref's lock file, and Git
    # refuses a batch that deletes that ref.
    _plant_ref_lock(reader.scratch, f"{locked}a")
    # A fetch that stopped midway leaves the lock file of a ref it never
    # wrote, which blocks no deletion.
    _plant_ref_lock(reader.scratch, f"{held}c")

    assert [lease["_key"] for lease in reader.list()] == ["a"]
    assert _listing_refs(reader.scratch) == [f"{locked}a"]


@pytest.mark.skipif(os.name != "posix", reason="Windows deletes no listing's refs")
def test_the_prune_runs_no_git_while_packed_refs_lock_is_held(tmp_path: Path, board_repo: Path) -> None:
    reader = _board(tmp_path, board_repo, "worker-b")
    reader._ensure_scratch()
    oid = _git("hash-object", "-w", "--stdin", cwd=reader.scratch, input_text="fetched\n").strip()
    pid, host = _gone_pid(), claims._this_host()
    stopped = [f"{claims._LIST_REF_PREFIX}{host}-{pid}-{digit * 32}/a" for digit in "012"]
    for ref in stopped:
        _git("update-ref", ref, oid, cwd=reader.scratch)
    # Every deletion takes packed-refs.lock, so Git would wait a second for
    # the held lock, then refuse.
    lock = reader.scratch / "packed-refs.lock"
    lock.touch()
    commands: list[str] = []

    def git(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        commands.append(args[0])
        return reader._git(args, **kwargs)

    reader._prune_stopped_listings(git)

    assert commands == []
    assert _listing_refs(reader.scratch) == stopped
    lock.unlink()
    reader._prune_stopped_listings(git)
    assert commands == ["for-each-ref", "update-ref"]
    assert _listing_refs(reader.scratch) == []


@pytest.mark.skipif(os.name != "posix", reason="Windows deletes no listing's refs")
def test_a_deletion_git_refuses_costs_the_prune_one_command_and_fails_nothing(tmp_path: Path, board_repo: Path) -> None:
    reader = _board(tmp_path, board_repo, "worker-b")
    reader._ensure_scratch()
    oid = _git("hash-object", "-w", "--stdin", cwd=reader.scratch, input_text="fetched\n").strip()
    pid, host = _gone_pid(), claims._this_host()
    stopped = [f"{claims._LIST_REF_PREFIX}{host}-{pid}-{digit * 32}/a" for digit in "012"]
    for ref in stopped:
        _git("update-ref", ref, oid, cwd=reader.scratch)
    commands: list[str] = []

    def git(args: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        commands.append(args[0])
        if args[0] == "update-ref":
            # Another Git takes packed-refs.lock after the prune looked for it, so Git refuses every deletion.
            (reader.scratch / "packed-refs.lock").touch()
        return reader._git(args, **kwargs)

    reader._prune_stopped_listings(git)

    assert commands == ["for-each-ref", "update-ref"]
    assert _listing_refs(reader.scratch) == stopped


def test_off_linux_the_host_name_alone_names_the_host(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Neither the boot ID nor the PID namespace counts there, so a host whose
    # /proc cannot give them is still named, and a listing's refs pruned.
    monkeypatch.setattr(claims, "sys", SimpleNamespace(platform="darwin"))
    monkeypatch.setattr(claims, "_BOOT_ID", str(tmp_path / "missing"))
    monkeypatch.setattr(claims, "_PID_NAMESPACE", str(tmp_path / "missing"))
    named = claims._this_host()
    assert named is not None and claims._LISTING_NAMESPACE_RE.fullmatch(f"{named}-1-{'0' * 32}")

    host = socket.gethostname()
    monkeypatch.setattr(claims.socket, "gethostname", lambda: host + "-other")
    assert claims._this_host() not in (None, named)


@pytest.mark.skipif(not sys.platform.startswith("linux"), reason="/proc tells a host's processes apart on Linux")
def test_a_listing_on_a_linux_host_proc_cannot_name_deletes_no_listings_refs(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _plant_lease(board_repo, "a")
    reader = _board(tmp_path, board_repo, "worker-b")
    reader._ensure_scratch()
    oid = _git("hash-object", "-w", "--stdin", cwd=reader.scratch, input_text="fetched\n").strip()
    # Containers in one pod share the host name and the boot ID, so with those
    # alone, another container's running listing could look stopped.
    partial = hashlib.sha256(os.fsencode(f"{socket.gethostname()}\0{Path(claims._BOOT_ID).read_text().strip()}"))
    stopped = f"{claims._LIST_REF_PREFIX}{partial.hexdigest()[:8]}-{_gone_pid()}-{'0' * 32}/a"
    _git("update-ref", stopped, oid, cwd=reader.scratch)
    monkeypatch.setattr(claims, "_PID_NAMESPACE", str(tmp_path / "missing"))

    assert claims._this_host() is None
    assert [lease["_key"] for lease in reader.list()] == ["a"]
    assert _listing_refs(reader.scratch) == [stopped]


def test_a_listing_on_windows_deletes_no_listings_refs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    board = _scratch_board(tmp_path)
    calls: list[list[str]] = []
    # os.kill(pid, 0) ends the process there, so no listing's process can be tested.
    monkeypatch.setattr(claims, "os", SimpleNamespace(name="nt"))

    board._prune_stopped_listings(lambda args, **kwargs: calls.append(args))

    assert calls == []


@pytest.mark.skipif(os.name != "posix", reason="process groups are POSIX")
def test_git_shares_its_callers_process_group_unless_isolated(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)
    probe = _alias("pgid", "ps -o pgid= -p $$")

    assert int(board._git(probe).stdout) == os.getpgrp()
    assert int(board._git(probe, isolated=True).stdout) != os.getpgrp()


@pytest.mark.skipif(os.name != "posix", reason="process groups are POSIX")
def test_git_off_the_main_thread_shares_its_callers_process_group_even_isolated(tmp_path: Path) -> None:
    board = _scratch_board(tmp_path)
    probe = _alias("pgid", "ps -o pgid= -p $$")
    groups: list[int] = []
    worker = threading.Thread(target=lambda: groups.append(int(board._git(probe, isolated=True).stdout)), daemon=True)
    worker.start()
    worker.join(timeout=30)

    assert groups == [os.getpgrp()]


@pytest.mark.skipif(os.name != "posix", reason="process groups and signals are POSIX")
@pytest.mark.parametrize("signum", [signal.SIGINT, signal.SIGTERM])
def test_git_ends_with_its_caller_when_a_worker_thread_runs_it(tmp_path: Path, signum: int) -> None:
    pid_file = tmp_path / "pid"
    script = (
        "import pathlib, threading\n"
        "from autoform_cli import claims\n"
        f"board = claims.ClaimBoard(pathlib.Path({str(tmp_path / 'unused.git')!r}), 'w', "
        f"pathlib.Path({str(tmp_path / 'scratch')!r}))\n"
        "board._ensure_scratch()\n"
        f"run = lambda: board._git({_alias('spawn', f'echo $$ > {pid_file}; exec sleep 30')!r}, isolated=True)\n"
        "worker = threading.Thread(target=run, daemon=True)\n"
        "worker.start()\n"
        "worker.join()\n"
    )
    caller = subprocess.Popen(
        [sys.executable, "-c", script],
        cwd=Path(claims.__file__).parents[1],
        start_new_session=True,
        stderr=subprocess.DEVNULL,
    )
    try:
        started_by = time.monotonic() + 10
        while not (pid_file.exists() and pid_file.read_text().strip()):
            assert time.monotonic() < started_by, "git never started its command"
            time.sleep(0.05)

        os.killpg(caller.pid, signum)

        assert caller.wait(timeout=10) != 0
        _assert_gone(int(pid_file.read_text()))
    except BaseException:
        # A failed run leaves the caller, or git and its command in their own session.
        with contextlib.suppress(OSError):
            os.killpg(caller.pid, signal.SIGKILL)
        with contextlib.suppress(OSError, ValueError):
            os.kill(int(pid_file.read_text()), signal.SIGKILL)
        caller.wait(timeout=10)
        raise


def test_list_runs_every_git_command_isolated_except_cleanup(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    calls = _counting(reader, monkeypatch)

    reader.list()

    isolated = {args[0]: bool(kwargs.get("isolated")) for args, kwargs in calls}
    assert isolated.pop("update-ref") is False
    assert {"fetch", "for-each-ref", "cat-file"} <= isolated.keys()
    assert all(isolated.values())


@pytest.mark.skipif(os.name != "posix", reason="these signals are POSIX")
@pytest.mark.parametrize("name", ["SIGTERM", "SIGHUP", "SIGQUIT"])
def test_git_reports_a_termination_its_caller_survives_as_a_transport_error(tmp_path: Path, name: str) -> None:
    signum = getattr(signal, name)
    board = _scratch_board(tmp_path)
    seen: list[int] = []

    def survive(received: int, frame: object) -> None:
        seen.append(received)

    # The guard replaces all three handlers, so a survived signal must put each one back.
    handlers = {getattr(signal, other): lambda received, frame: None for other in ("SIGTERM", "SIGHUP", "SIGQUIT")}
    handlers[signum] = survive
    previous = {each: signal.signal(each, handler) for each, handler in handlers.items()}
    timer = threading.Timer(0.5, os.kill, (os.getpid(), signum))
    try:
        timer.start()
        with pytest.raises(claims.ClaimTransportError, match=name):
            board._git(_alias("hang", "sleep 30"), isolated=True)
        assert {each: signal.getsignal(each) for each in handlers} == handlers
    finally:
        timer.cancel()
        for each, handler in previous.items():
            signal.signal(each, handler)

    assert seen == [signum]


@pytest.mark.skipif(os.name != "posix", reason="these signals are POSIX")
def test_a_listing_puts_back_the_signal_handlers_it_replaced(tmp_path: Path, board_repo: Path) -> None:
    owner = _board(tmp_path, board_repo, "worker-a")
    assert owner.acquire("a")
    reader = _board(tmp_path, board_repo, "worker-b")
    handlers = {getattr(signal, name): lambda received, frame: None for name in ("SIGTERM", "SIGHUP", "SIGQUIT")}
    previous = {signum: signal.signal(signum, handler) for signum, handler in handlers.items()}
    try:
        assert [item["_key"] for item in reader.list()] == ["a"]
        assert {signum: signal.getsignal(signum) for signum in handlers} == handlers
    finally:
        for signum, handler in previous.items():
            signal.signal(signum, handler)


@pytest.mark.skipif(os.name != "posix", reason="process groups and signals are POSIX")
@pytest.mark.parametrize("signum", [signal.SIGINT, signal.SIGTERM])
def test_interrupting_an_acquire_leaves_no_ref_lock_on_the_board(
    tmp_path: Path, board_repo: Path, signum: int
) -> None:
    marker = tmp_path / "locked"
    hook = board_repo / "hooks" / "reference-transaction"
    hook.parent.mkdir(exist_ok=True)
    # Hold the claim ref's lock, as a push interrupted mid-update does.
    hook.write_text(f'#!/bin/sh\nif [ "$1" = prepared ]; then touch \'{marker}\'; sleep 30; fi\n')
    hook.chmod(0o755)
    script = (
        "import pathlib\n"
        "from autoform_cli import claims\n"
        f"board = claims.ClaimBoard(pathlib.Path({str(board_repo)!r}), 'w', pathlib.Path({str(tmp_path / 'scratch')!r}))\n"
        "board.acquire('x')\n"
    )
    # Its own session stands in for a terminal's foreground process group.
    caller = subprocess.Popen(
        [sys.executable, "-c", script], cwd=Path(claims.__file__).parents[1], start_new_session=True
    )
    try:
        started_by = time.monotonic() + 20
        while not marker.exists():
            assert time.monotonic() < started_by, "the push never took the claim ref's lock"
            time.sleep(0.05)

        os.killpg(caller.pid, signum)
        caller.wait(timeout=10)
    finally:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(caller.pid, signal.SIGKILL)

    lock = board_repo / "refs" / "autoform-claims" / "x.lock"
    gone_by = time.monotonic() + 5
    while lock.exists() and time.monotonic() < gone_by:
        time.sleep(0.05)
    assert not lock.exists()


def test_list_of_targets_reads_only_them_on_a_board_of_thousands(
    tmp_path: Path, board_repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Thousands of claims and unrelated branches, as a busy project's origin holds.
    first, last = _plant_lease(board_repo, "k0000"), _plant_lease(board_repo, "k3549")
    refs = {f"{claims.CLAIM_REF_PREFIX}k{index:04d}": first for index in range(1, 3549)}
    refs.update({f"refs/heads/branch-{index}": first for index in range(2000)})
    refs[f"{claims.CLAIM_REF_PREFIX}k0000"] = first
    refs[f"{claims.CLAIM_REF_PREFIX}k3549"] = last
    for ref in (f"{claims.CLAIM_REF_PREFIX}k0000", f"{claims.CLAIM_REF_PREFIX}k3549"):
        _git("update-ref", "-d", ref, cwd=board_repo)
    (board_repo / "packed-refs").write_text(
        "# pack-refs with: peeled fully-peeled sorted \n" + "".join(f"{oid} {ref}\n" for ref, oid in sorted(refs.items()))
    )
    reader = _board(tmp_path, board_repo, "worker-b")
    calls = _counting(reader, monkeypatch)
    started = time.monotonic()

    listed = reader.list(["k3549", "k0000", "absent"], timeout=30)

    assert [(lease["_key"], lease["_oid"], lease["_malformed"]) for lease in listed] == [
        ("k0000", first, False),
        ("k3549", last, False),
    ]
    [fetch] = [kwargs for args, kwargs in calls if args[0] == "fetch"]
    assert len([line for line in str(fetch["input_text"]).splitlines() if not line.startswith("^")]) == 2
    assert len(calls) <= 7
    assert time.monotonic() - started < 15


def _args(repo: Path, scratch: Path, *command: str) -> list[str]:
    return [
        "claim",
        *command,
        "--repo",
        str(repo),
        "--worker-id",
        "worker-a",
        "--scratch",
        str(scratch),
    ]


def test_claim_cli_acquire_list_release_round_trip(tmp_path: Path, board_repo: Path, capsys) -> None:
    scratch = tmp_path / "scratch"
    node_id = "chapter/main theorem"

    assert main(_args(board_repo, scratch, "acquire", node_id)) == 0
    assert "acquired chapter/main theorem" in capsys.readouterr().out
    assert main(_args(board_repo, scratch, "list")) == 0
    leases = json.loads(capsys.readouterr().out)
    assert leases[0]["_key"] == claims.author_claim_key(node_id)
    assert leases[0]["owner"] == "worker-a"
    assert main(_args(board_repo, scratch, "release", node_id)) == 0
    assert "released chapter/main theorem" in capsys.readouterr().out


def test_claim_cli_refuses_live_peer_and_requires_identity(tmp_path: Path, board_repo: Path, capsys) -> None:
    first = tmp_path / "first"
    second = tmp_path / "second"
    assert main(_args(board_repo, first, "acquire", "node")) == 0
    capsys.readouterr()

    peer = [
        "claim",
        "acquire",
        "node",
        "--repo",
        str(board_repo),
        "--worker-id",
        "worker-b",
        "--scratch",
        str(second),
    ]
    assert main(peer) == 1
    assert "ownership is held or unverifiable" in capsys.readouterr().out

    assert main(["claim", "list", "--repo", str(board_repo), "--scratch", str(second)]) == 1
    assert "--worker-id" in capsys.readouterr().err


def test_claim_cli_transport_failure_is_nonzero(tmp_path: Path, capsys) -> None:
    missing = tmp_path / "missing" / "claims.git"
    assert main(_args(missing, tmp_path / "scratch", "acquire", "node")) == 1
    assert "error:" in capsys.readouterr().out


@pytest.mark.skipif(os.name == "nt", reason="Windows writes a lone surrogate in a path as UTF-8, not as that byte")
@pytest.mark.parametrize(("command", "stream"), [(("acquire", "node"), "out"), (("list",), "err")])
def test_claim_cli_names_a_byte_of_the_boards_path_that_is_not_utf8(
    tmp_path: Path, capsys, command: tuple[str, ...], stream: str
) -> None:
    # Git's message names the board. Read with a surrogate for that byte, it
    # could not be printed.
    missing = tmp_path / "bo\udcffard"
    assert main(_args(missing, tmp_path / "scratch", *command)) == 1
    assert "bo\\xffard' does not appear to be a git repository" in getattr(capsys.readouterr(), stream)


@pytest.mark.skipif(
    not sys.platform.startswith("linux"),
    reason="APFS refuses a name that is not UTF-8, and Windows writes a lone surrogate as UTF-8",
)
def test_claim_cli_names_a_lock_file_on_a_board_whose_path_is_not_utf8(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    repo = tmp_path / "bo\udcffard"
    _git("init", "--bare", "--quiet", str(repo))
    key = claims.author_claim_key("node")
    _plant_ref_lock(repo, claims.CLAIM_REF_PREFIX + key)
    _plant_ref_lock(repo, claims.CLAIM_REF_PREFIX + "bad\udcff")
    named = f"bo\\xffard/{claims.CLAIM_REF_PREFIX}{key}.lock (modified 2023-11-14T22:13:20Z)"

    # Printed on stdout with a surrogate for that byte, the lock's path ended
    # `claim acquire` in a UnicodeEncodeError.
    assert main(_args(repo, tmp_path / "scratch", "acquire", "node")) == 1
    assert named in capsys.readouterr().out
    assert main(_args(repo, tmp_path / "scratch", "list")) == 0
    warned = capsys.readouterr().err
    assert named in warned
    assert f"blocks updates of {claims.CLAIM_REF_PREFIX}bad\\xff;" in warned


def test_claim_cli_refuses_malformed_remote_lease(tmp_path: Path, board_repo: Path, capsys) -> None:
    node_id = "node"
    _plant_message(board_repo, claims.author_claim_key(node_id), "not json")

    assert main(_args(board_repo, tmp_path / "scratch", "acquire", node_id)) == 1
    assert "invalid lease JSON" in capsys.readouterr().out


def _claim_refs(repo: Path) -> list[str]:
    return sorted(_git("for-each-ref", "--format=%(refname)", claims.CLAIM_REF_PREFIX, cwd=repo).split())


def _peer_args(repo: Path, scratch: Path, *command: str) -> list[str]:
    return ["claim", *command, "--repo", str(repo), "--worker-id", "worker-b", "--scratch", str(scratch)]


def test_claim_cli_single_node_output_is_unchanged(tmp_path: Path, board_repo: Path, capsys) -> None:
    # One target takes the single-key path, whose refusal names no blocking reason.
    scratch = tmp_path / "scratch"
    key = claims.author_claim_key("node")

    assert main(_args(board_repo, scratch, "acquire", "node")) == 0
    assert capsys.readouterr().out == f"acquired node ({key})\n"
    assert main(_peer_args(board_repo, tmp_path / "peer", "acquire", "node")) == 1
    assert capsys.readouterr().out == "error: could not acquire node; ownership is held or unverifiable\n"
    assert main(_args(board_repo, scratch, "release", "node")) == 0
    assert capsys.readouterr().out == f"released node ({key})\n"


def test_claim_cli_multi_node_round_trip_prints_one_line_per_target(tmp_path: Path, board_repo: Path, capsys) -> None:
    scratch = tmp_path / "scratch"
    nodes = ["chapter/main theorem", "chapter/helper"]

    def expected(past_tense: str) -> str:
        return "".join(f"{past_tense} {node} ({claims.author_claim_key(node)})\n" for node in nodes)

    assert main(_args(board_repo, scratch, "acquire", *nodes, "--note", "revision")) == 0
    assert capsys.readouterr().out == expected("acquired")
    assert main(_args(board_repo, scratch, "list")) == 0
    leases = json.loads(capsys.readouterr().out)
    assert sorted(lease["_key"] for lease in leases) == sorted(claims.author_claim_key(node) for node in nodes)
    assert {(lease["owner"], lease["note"]) for lease in leases} == {("worker-a", "revision")}
    assert main(_args(board_repo, scratch, "release", *nodes)) == 0
    assert capsys.readouterr().out == expected("released")
    assert _claim_refs(board_repo) == []


def test_claim_cli_acquire_without_a_note_drops_the_note(tmp_path: Path, board_repo: Path, capsys) -> None:
    """The owner's next acquire replaces its lease, note included, so one without `--note` leaves none."""
    scratch = tmp_path / "scratch"

    def listed() -> dict:
        capsys.readouterr()
        assert main(_args(board_repo, scratch, "list")) == 0
        [lease] = json.loads(capsys.readouterr().out)
        assert lease["owner"] == "worker-a"
        return lease

    assert main(_args(board_repo, scratch, "acquire", "chapter/result", "--note", "branch-a")) == 0
    assert listed()["note"] == "branch-a"
    assert main(_args(board_repo, scratch, "acquire", "chapter/result")) == 0
    assert "note" not in listed()


def test_claim_cli_leases_record_their_target_and_stay_until_released(
    tmp_path: Path, board_repo: Path, capsys
) -> None:
    """`claim list` gives back the exact target `claim release` takes."""
    scratch = tmp_path / "scratch"
    nodes = ["chapter/main theorem", "lean-module/Project.Basic", "single"]

    def listed() -> dict[str, dict]:
        capsys.readouterr()
        assert main(_args(board_repo, scratch, "list")) == 0
        return {lease["_key"]: lease for lease in json.loads(capsys.readouterr().out)}

    assert main(_args(board_repo, scratch, "acquire", *nodes[:2])) == 0
    assert main(_args(board_repo, scratch, "acquire", nodes[2], "--note", "branch-s")) == 0
    leases = listed()
    assert {key: lease["target"] for key, lease in leases.items()} == {claims.author_claim_key(n): n for n in nodes}
    assert not any(lease["_malformed"] or lease["_expired"] for lease in leases.values())
    assert {lease["expires_at"] for lease in leases.values()} == {32503680000}
    assert leases[claims.author_claim_key(nodes[2])]["note"] == "branch-s"
    targets = [lease["target"] for lease in leases.values()]
    assert sorted(targets) == sorted(nodes)
    assert main(_args(board_repo, scratch, "release", *targets)) == 0
    assert _claim_refs(board_repo) == []


def test_claim_cli_acquire_records_the_target_an_older_lease_lacks(tmp_path: Path, board_repo: Path, capsys) -> None:
    """A lease 0.6 wrote has no target; its owner's next acquire through the CLI records the target given."""
    nodes = ["old single", "old batch a", "old batch b"]
    now = time.time()
    for node in nodes:
        _plant_lease(board_repo, claims.author_claim_key(node), owner="worker-a", acquired_at=now, expires_at=now + 1500)
    scratch = tmp_path / "scratch"

    assert main(_args(board_repo, scratch, "acquire", nodes[0])) == 0
    assert main(_args(board_repo, scratch, "acquire", *nodes[1:])) == 0
    capsys.readouterr()
    assert main(_args(board_repo, scratch, "list")) == 0

    leases = json.loads(capsys.readouterr().out)
    assert {lease["_key"]: lease["target"] for lease in leases} == {claims.author_claim_key(n): n for n in nodes}


def test_a_lease_acquired_without_a_target_records_none(tmp_path: Path, board_repo: Path) -> None:
    board = _board(tmp_path, board_repo, "worker-a")

    assert board.acquire("plain")
    assert board.acquire_many(["one", "two"])
    assert ["target" in lease for lease in board.list()] == [False, False, False]


def test_claim_cli_multi_node_failure_changes_no_claim(tmp_path: Path, board_repo: Path, capsys) -> None:
    scratch = tmp_path / "scratch"
    assert main(_peer_args(board_repo, tmp_path / "peer", "acquire", "b")) == 0
    capsys.readouterr()

    assert main(_args(board_repo, scratch, "acquire", "a", "b", "c")) == 1
    captured = capsys.readouterr()
    assert captured.out == "error: could not acquire a, b, c; no claim was acquired: held by another worker: b\n"
    assert captured.err == ""
    assert _claim_refs(board_repo) == [claims.CLAIM_REF_PREFIX + claims.author_claim_key("b")]

    assert main(_args(board_repo, scratch, "acquire", "a")) == 0
    capsys.readouterr()
    assert main(_args(board_repo, scratch, "release", "a", "b")) == 1
    assert capsys.readouterr().out == (
        "error: could not release a, b; no claim was released: not held by this worker: b\n"
    )
    assert _claim_refs(board_repo) == sorted(
        claims.CLAIM_REF_PREFIX + claims.author_claim_key(node) for node in ("a", "b")
    )


def test_claim_cli_multi_node_names_a_malformed_claim(tmp_path: Path, board_repo: Path, capsys) -> None:
    _plant_message(board_repo, claims.author_claim_key("b"), "not json")

    assert main(_args(board_repo, tmp_path / "scratch", "acquire", "a", "b")) == 1
    assert capsys.readouterr().out == "error: could not acquire a, b; no claim was acquired: malformed lease: b\n"
    assert _claim_refs(board_repo) == [claims.CLAIM_REF_PREFIX + claims.author_claim_key("b")]


def test_claim_cli_rejects_duplicate_targets_before_touching_the_board(
    tmp_path: Path, board_repo: Path, capsys
) -> None:
    scratch = tmp_path / "scratch"

    assert main(_args(board_repo, scratch, "acquire", "a", "b", "a")) == 2
    captured = capsys.readouterr()
    assert captured.err == "error: duplicate claim target: a\n"
    assert captured.out == ""
    assert _claim_refs(board_repo) == []
    assert not scratch.exists()


def test_claim_cli_multi_node_transport_failure_is_nonzero(tmp_path: Path, capsys) -> None:
    missing = tmp_path / "missing" / "claims.git"
    assert main(_args(missing, tmp_path / "scratch", "acquire", "a", "b")) == 1
    assert capsys.readouterr().out.startswith("error: ")


def test_claim_cli_names_a_stale_ref_lock_and_list_warns_about_it(
    tmp_path: Path, board_repo: Path, capsys, monkeypatch
) -> None:
    monkeypatch.setattr(claims, "_LOCK_GRACE_S", 0.1)
    scratch = tmp_path / "scratch"
    ref = claims.CLAIM_REF_PREFIX + claims.author_claim_key("a")
    lock = _plant_ref_lock(board_repo, ref)
    described = f"Git lock file {lock.resolve()} (modified 2023-11-14T22:13:20Z) blocks updates of {ref}"

    assert main(_args(board_repo, scratch, "acquire", "a")) == 1
    assert capsys.readouterr().out == (
        f"error: {described}. Git leaves a lock file behind when a process stops while updating a ref; "
        "if no Git process is using the claim board, delete it and retry\n"
    )

    assert main(_args(board_repo, scratch, "list")) == 0
    captured = capsys.readouterr()
    assert captured.out == "[]\n"
    assert captured.err == f"warning: {described}; if no Git process is using the claim board, delete it\n"
    assert lock.exists()


def test_claim_cli_list_prints_each_entry_with_the_lease_fields_and_its_own(
    tmp_path: Path, board_repo: Path, capsys
) -> None:
    # `claim list` JSON is a contract: a lease's fields, a malformed ref's, and the `_` fields the listing adds.
    scratch = tmp_path / "scratch"
    assert main(_args(board_repo, scratch, "acquire", "node", "--note", "branch-a")) == 0
    _plant_message(board_repo, claims.author_claim_key("broken"), "not json")
    capsys.readouterr()

    assert main(_args(board_repo, scratch, "list")) == 0
    listed = {lease["_key"]: lease for lease in json.loads(capsys.readouterr().out)}
    lease, broken = listed[claims.author_claim_key("node")], listed[claims.author_claim_key("broken")]

    listing = {"_key", "_oid", "_malformed", "_expired"}
    fields = {"schema", "owner", "host", "pid", "acquired_at", "expires_at", "resource", "note", "target"}
    assert set(lease) == fields | listing
    assert (lease["schema"], lease["owner"], lease["note"], lease["target"]) == (
        claims.CLAIM_SCHEMA, "worker-a", "branch-a", "node"
    )
    assert isinstance(lease["pid"], int) and isinstance(lease["host"], str) and lease["host"]
    assert (lease["_malformed"], lease["_expired"]) == (False, False)
    assert set(broken) == {"schema", "resource", "_error"} | listing
    assert (broken["schema"], broken["_malformed"], broken["_expired"]) == ("unreadable", True, False)
    assert all(re.fullmatch(r"[0-9a-f]{40}", entry["_oid"]) for entry in (lease, broken))


def test_claim_cli_lists_only_the_named_targets(tmp_path: Path, board_repo: Path, capsys) -> None:
    scratch = tmp_path / "scratch"
    assert main(_args(board_repo, scratch, "acquire", "node-a", "node-b")) == 0
    capsys.readouterr()

    assert main(_args(board_repo, scratch, "list", "node-b", "node-absent")) == 0
    captured = capsys.readouterr()

    assert [lease["_key"] for lease in json.loads(captured.out)] == [claims.author_claim_key("node-b")]
    assert captured.err == ""


def test_claim_cli_list_refuses_a_duplicate_target(tmp_path: Path, board_repo: Path, capsys) -> None:
    assert main(_args(board_repo, tmp_path / "scratch", "list", "node-a", "node-a")) == 2
    captured = capsys.readouterr()
    assert captured.out == ""
    assert captured.err == "error: duplicate claim target: node-a\n"


def test_claim_cli_list_labels_a_timeout(tmp_path: Path, capsys, monkeypatch) -> None:
    monkeypatch.setenv("GIT_CONFIG_COUNT", "1")
    monkeypatch.setenv("GIT_CONFIG_KEY_0", "protocol.ext.allow")
    monkeypatch.setenv("GIT_CONFIG_VALUE_0", "always")
    args = ["claim", "list", "--repo", "ext::sleep 30", "--worker-id", "worker-a"]

    assert main([*args, "--scratch", str(tmp_path / "scratch"), "--timeout", "1"]) == 1
    captured = capsys.readouterr()

    assert captured.out == ""
    assert captured.err == (
        "error: timeout: ran out of time after 1s while fetching the claim board\n"
    )


def test_claim_cli_list_labels_a_transport_failure(tmp_path: Path, capsys) -> None:
    missing = tmp_path / "missing" / "claims.git"

    assert main(_args(missing, tmp_path / "scratch", "list")) == 1
    captured = capsys.readouterr()

    assert captured.out == ""
    assert captured.err.startswith("error: transport: ")


def test_claim_cli_list_labels_contention(tmp_path: Path, board_repo: Path, capsys, monkeypatch) -> None:
    def contended(self: claims.ClaimBoard, *args: object, **kwargs: object) -> list[dict[str, object]]:
        raise claims.ClaimContentionError("the claim board refused 3 fetches because claim refs kept moving")

    monkeypatch.setattr(claims.ClaimBoard, "list", contended)

    assert main(_args(board_repo, tmp_path / "scratch", "list")) == 1
    captured = capsys.readouterr()
    assert captured.out == ""
    assert captured.err == (
        "error: contention: the claim board refused 3 fetches because claim refs kept moving\n"
    )


def test_claim_cli_list_names_a_slow_step_on_stderr(tmp_path: Path, board_repo: Path, capsys, monkeypatch) -> None:
    seen: dict[str, object] = {}

    def slow(
        self: claims.ClaimBoard, keys: object = None, *, timeout: object = None, progress=None, warn=None
    ) -> list[object]:
        seen.update(keys=keys, timeout=timeout)
        progress("fetching 1 claim refs")
        return []

    monkeypatch.setattr(claims.ClaimBoard, "list", slow)

    assert main([*_args(board_repo, tmp_path / "scratch", "list", "node-a"), "--timeout", "7"]) == 0
    captured = capsys.readouterr()
    assert captured.out == "[]\n"
    assert captured.err == "claim list: fetching 1 claim refs...\n"
    assert seen == {"keys": [claims.author_claim_key("node-a")], "timeout": 7.0}


def test_claim_cli_list_without_targets_passes_none_and_the_default_timeout(
    tmp_path: Path, board_repo: Path, capsys, monkeypatch
) -> None:
    seen: dict[str, object] = {}

    def record(
        self: claims.ClaimBoard, keys: object = None, *, timeout: object = None, progress=None, warn=None
    ) -> list[object]:
        seen.update(keys=keys, timeout=timeout)
        return []

    monkeypatch.setattr(claims.ClaimBoard, "list", record)

    assert main(_args(board_repo, tmp_path / "scratch", "list")) == 0
    assert seen == {"keys": None, "timeout": 120.0}
