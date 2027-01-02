"""`autoform task claim` and `autoform task release`, with gh and GitHub's API mocked and git real, on a folder standing
for github.com (github_folder), so a claim's branch, empty commit and pushed ref go where the remote's real addresses
say, and so does what happens to them when its pull request cannot be created."""

from __future__ import annotations

import json
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from urllib.parse import unquote

import pytest

from autoform_cli import __main__ as cli, github, picker, tasks
from autoform_cli.picker import Failure
from tests.github_folder import git, serve
from tests.in_progress_fixture import COMMA_NODE, NODE, NODE2, T1, T2, T3, T4, ago, row, write

URL = "https://github.com/facebookresearch/atlas-lean/pull/"
UPSTREAM, FORK = "https://github.com/facebookresearch/atlas-lean.git", "git@github.com:alice/atlas-lean.git"
DOCS = "(docs/contributing/picking-work.md#picking-a-task)"
# A `Graph:` line inside a comment is no place for the claim lines: they would claim nothing there.
TEMPLATE = ("## Summary\n\n<!-- Name the work on a plain `Tasks:` or `Nodes:` line, never here:\nGraph: is below.\n-->\n"
            "Graph:\n\n## Checks\n")
#: Upstream main's public-reference check, as these tests have it: it logs each run to $CHECKED and finds something in
#: a title holding "secret"; one holding "race" makes it push the claim's branch to the fork first, as another claim
#: could in that moment: at main, or, with "twin" too, at the claim's very commit.
CHECK = """\
import json, os, subprocess, sys

arguments = sys.argv[1:]
at = arguments.index("--metadata") + 1
with open(arguments[at], encoding="utf-8") as file:
    metadata = json.load(file)
arguments[at] = "METADATA"
if "race" in metadata["title"]:
    tip = arguments[arguments.index("--head") + 1] if "twin" in metadata["title"] else "main"
    subprocess.run(["git", "push", "-q", "git@github.com:alice/atlas-lean.git",
                    tip + ":refs/heads/" + metadata["branch"]], check=True)
report = {"arguments": arguments, "metadata": metadata, "isolated": sys.flags.isolated,
          "tokens": sorted({"GH_TOKEN", "GITHUB_TOKEN"} & set(os.environ)),
          "findings": [{"location": "PR title"}] if "secret" in metadata["title"] else []}
with open(os.environ["CHECKED"], "a", encoding="utf-8") as log:
    log.write(json.dumps(report) + "\\n")
print(json.dumps(report))
sys.exit(1 if report["findings"] else 0)
"""


class GitHub:
    """gh and GitHub's API as the commands see them: each gh call kept with its input; `gh pr create` making #42, or
    whatever *create* does; `gh pr list --author @me` answering *pulls*, and `gh pr view` *view*; the live search
    answering *search*, or raising it."""

    def __init__(self) -> None:
        self.calls: list[tuple[tuple[str, ...], str | None]] = []
        self.searches: list[tuple[str, str | None]] = []
        self.search: dict | Failure = {"incomplete_results": False, "total_count": 0, "items": []}
        self.create: Callable[[], str] = lambda: f"{URL}42\n"
        self.pulls: list[dict] = []
        self.view: dict = {}

    def gh(self, *arguments: str, stdin: str | None = None) -> str:
        self.calls.append((arguments, stdin))
        return self.create() if arguments[:2] == ("pr", "create") else ""

    def gh_json(self, *arguments: str) -> object:
        self.calls.append((arguments, None))
        return self.view if arguments[1] == "view" else self.pulls

    def request(self, url: str, token: str | None = None, data: bytes | None = None, received: dict | None = None):
        self.searches.append((unquote(url), token))
        if isinstance(self.search, Failure):
            raise self.search
        return json.dumps(self.search).encode()


@pytest.fixture
def hub(monkeypatch: pytest.MonkeyPatch) -> GitHub:
    fake = GitHub()
    monkeypatch.setenv("GH_TOKEN", "a-token")
    for name in ("ATLAS_GITHUB_LOGIN", "GITHUB_TOKEN"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setattr(github, "gh", fake.gh)
    monkeypatch.setattr(github, "gh_json", fake.gh_json)
    monkeypatch.setattr(github, "login", lambda: "alice")
    monkeypatch.setattr(picker, "request", fake.request)
    return fake


@pytest.fixture
def data(tmp_path: Path) -> Path:
    return write(tmp_path / "data")


@pytest.fixture
def clone(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, hub: GitHub) -> SimpleNamespace:
    """alice's clone, whose `origin` fetches from upstream and pushes to her fork (`fork`); upstream main (`main`)
    holds the pull request template, a CODEOWNERS naming bob and the public-reference check, CHECK, logging to
    `checked`."""
    folder, checked = serve(tmp_path, monkeypatch, "facebookresearch/atlas-lean", "alice/atlas-lean"), tmp_path / "checked"
    monkeypatch.setenv("CHECKED", str(checked))
    root = tmp_path / "atlas-lean"
    git(tmp_path, "init", "-q", "-b", "main", str(root))
    files = {".github/pull_request_template.md": TEMPLATE, ".github/CODEOWNERS": "* @bob @maintainers/core\n",
             "scripts/checks/check_public_references.py": CHECK}
    for name, text in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_bytes(text.encode())
    git(root, "add", "-A")
    git(root, "commit", "-q", "-m", "main")
    git(root, "remote", "add", "origin", UPSTREAM)
    git(root, "remote", "set-url", "--push", "origin", FORK)
    git(root, "push", "-q", UPSTREAM, "main")
    monkeypatch.chdir(root)
    return SimpleNamespace(root=root, fork=folder / "alice/atlas-lean.git", main=git(root, "rev-parse", "HEAD"),
                           checked=checked)


def test_claim_pushes_an_empty_commit_on_main_and_opens_a_draft_naming_the_ids(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root, main = clone.root, clone.main
    assert cli.main(["task", "claim", T1, NODE, "--data", str(data)]) == 0
    branch = f"atlas/{T1}"
    assert capsys.readouterr().out == f"Claimed {T1}, {NODE} with draft #42 {URL}42; work on its branch {branch}.\n"
    commit = git(clone.fork, "rev-parse", f"refs/heads/{branch}")
    assert git(root, "rev-parse", branch) == commit
    assert git(root, "rev-parse", f"{commit}^{{tree}}", f"{commit}^@") == git(root, "rev-parse", "main^{tree}") + "\n" + main
    assert git(root, "log", "-1", "--format=%B", commit) == f"Claim {T1}, {NODE}"
    body = ("## Summary\n\n<!-- Name the work on a plain `Tasks:` or `Nodes:` line, never here:\nGraph: is below.\n-->\n"
            f"Tasks: {T1}\nNodes: {NODE}\nGraph:\n\n## Checks")
    title = "statement: Algebra/groups/sylow"
    assert hub.calls == [(("pr", "create", "--draft", "--base", "main", "--head", f"alice:{branch}",
                           "--title", title, "--body-file", "-"), body)]
    assert picker.claim_ids(body) == {T1, NODE}  # as the in-progress list reads it back
    # Before the push, main's public-reference check read what the claim publishes, isolated and without the token.
    assert json.loads(clone.checked.read_text()) == {
        "arguments": ["--repo-root", str(root), "--base", main, "--head", commit, "--metadata", "METADATA",
                      "--public", main],
        "metadata": {"branch": branch, "title": title, "body": body}, "isolated": 1, "tokens": [], "findings": []}
    # The last check searched GitHub for each id once, with the token.
    assert [(f'"{T1}"' in url, f'"{NODE}"' in url, token) for url, token in hub.searches] == [
        (True, False, "a-token"), (False, True, "a-token")]


def test_claim_without_a_template_gives_a_node_holding_a_comma_a_line_of_its_own(
    clone: SimpleNamespace, hub: GitHub, data: Path
) -> None:
    root = clone.root
    git(root, "rm", "-q", ".github/pull_request_template.md")
    git(root, "commit", "-q", "-m", "no template")
    git(root, "push", "-q", UPSTREAM, "main")
    git(root, "remote", "set-url", "--push", "origin", UPSTREAM)  # alice may push to upstream itself
    assert cli.main(["task", "claim", COMMA_NODE, NODE, "--data", str(data)]) == 0
    [(arguments, body)] = hub.calls
    assert body == f"Nodes: {NODE}\nNodes: {COMMA_NODE}\n"
    assert {NODE, COMMA_NODE} <= picker.claim_ids(body)
    assert arguments[5:9] == ("--head", "atlas/Combinatorics/graphs/turan-extremal", "--title", f"graph: {COMMA_NODE}")


def test_a_pull_request_that_cannot_be_created_leaves_its_branch_pushed_and_kept(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    def fail() -> str:
        raise Failure("gh pr create: HTTP 502")

    hub.create, branch = fail, f"atlas/{T1}"
    assert cli.main(["task", "claim", T1, "--data", str(data)]) == 1
    assert capsys.readouterr().err.splitlines()[-1] == (
        f"error: gh pr create: HTTP 502 ({branch} is pushed where origin pushes, and kept here, with no pull request "
        "unless gh made one all the same: open one from it, or delete it)")
    commit = git(clone.fork, "rev-parse", branch)  # no delete was pushed
    assert (git(clone.root, "rev-parse", branch), git(clone.root, "log", "-1", "--format=%s", commit)) == (
        commit, f"Claim {T1}")


def refusal(clone: SimpleNamespace, hub: GitHub, capsys: pytest.CaptureFixture[str], *arguments: str) -> str:
    """The error `task claim` stops with, having written nothing: no ref here or on the fork, no gh call."""
    refs = git(clone.root, "for-each-ref"), git(clone.fork, "for-each-ref")
    assert cli.main(["task", "claim", *arguments]) == 1
    assert (git(clone.root, "for-each-ref"), git(clone.fork, "for-each-ref")) == refs
    assert hub.calls == []
    return capsys.readouterr().err.splitlines()[-1]


def test_claim_refuses_an_id_the_job_list_lacks_or_a_list_holds(
    clone: SimpleNamespace, hub: GitHub, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    merged = {"pr": 8, "author": "bob", "created": ago(days=3), "merged": ago(hours=3),
              "claims": {"tasks": [T3], "nodes": []}}
    # #10, a lapsed draft, holds nothing: #5 holds T1, though it claimed T1 later.
    data = str(write(tmp_path / "data", [row(5, "awaiting-author", tasks=[T1]),
                                         row(6, "awaiting-author", nodes=[NODE], takeover=True, author_acted=ago(days=8)),
                                         row(9, nodes=[COMMA_NODE], lapsed=True),
                                         row(10, tasks=[T1], lapsed=True, created=ago(days=5))],
                     [merged], public={T2: {"by": "pr#12", "state": "in_review"}}))
    unknown = f"af_{'f' * 24}"
    for item, error in [
        (unknown, f"{unknown} is neither a task (af_...) nor a graph node of the job list"),
        (T1, f"{T1} is held by #5 {DOCS}"),
        (NODE, f"{NODE} is held by #6, which can be taken over {DOCS}"),
        (T3, f"{T3} is held by #8, merged since the job list was built {DOCS}"),
        (T2, f"{T2} is held, as claims-public.json.gz says {DOCS}"),
    ]:
        assert refusal(clone, hub, capsys, COMMA_NODE, item, "--data", data) == f"error: {error}"
    assert hub.searches == []  # a lapsed draft holds nothing, and nothing was searched before every id passed


def test_claim_refuses_lists_it_cannot_trust_for_a_claim(
    clone: SimpleNamespace, hub: GitHub, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    stale = write(tmp_path / "stale", indexed_through=ago(hours=7))
    assert refusal(clone, hub, capsys, T1, "--data", str(stale)) == (
        "error: the in-progress list is more than six hours old, so its claims cannot be trusted for a claim; try "
        "again later")
    data = write(tmp_path / "data")
    (data / "claims-public.json.gz").unlink()
    assert refusal(clone, hub, capsys, T1, "--data", str(data)) == (
        f"error: no claims-public.json.gz read from {data}, so a claim could take a task taken without a pull request; "
        "try again later, or pass --claims")


def test_claim_refuses_what_the_live_search_finds_or_cannot_check(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch
) -> None:
    hub.search = {"incomplete_results": False, "total_count": 1,
                  "items": [{"number": 77, "body": f"Tasks: {T2}", "user": {"login": "bob"}}]}
    assert refusal(clone, hub, capsys, T1, T2, "--data", str(data)) == (
        f"error: {T2} is claimed by an open pull request that the in-progress list does not show yet")
    hub.search = Failure("GitHub's API limit is used up")
    assert refusal(clone, hub, capsys, T1, "--data", str(data)) == (
        f"error: {T1} could not be checked on GitHub (failed: GitHub's API limit is used up), so nothing was claimed")
    monkeypatch.delenv("GH_TOKEN")
    monkeypatch.setattr(picker, "gh_token", lambda user: None)
    assert refusal(clone, hub, capsys, T1, "--data", str(data)) == (
        f"error: {T1} could not be checked on GitHub (no token), so nothing was claimed")


def test_claim_refuses_a_branch_that_exists_here_or_where_the_remote_pushes(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    # Upstream, where origin fetches from, has neither branch: the fork, where it pushes, has `mine`. Here, a branch
    # `topic` leaves no room for `topic/claim`.
    git(clone.root, "branch", f"atlas/{T1}")
    git(clone.root, "branch", "topic")
    git(clone.root, "push", "-q", FORK, "main:refs/heads/mine")
    for branch, arguments in [(f"atlas/{T1}", [T1]), ("topic/claim", [T2, "--branch", "topic/claim"])]:
        error = refusal(clone, hub, capsys, *arguments, "--data", str(data))
        assert error.startswith(f"error: the branch {branch} cannot be made here (git update-ref: ")
        assert error.endswith("): name another with --branch")
    assert refusal(clone, hub, capsys, T2, "--branch", "mine", "--data", str(data)) == (
        "error: the branch mine exists already where origin pushes: name another with --branch")
    assert refusal(clone, hub, capsys, T2, "--branch", "a..b", "--data", str(data)) == (
        "error: git check-ref-format: fatal: 'a..b' is not a valid branch name")


@pytest.mark.parametrize("title", ["A race", "A twin race"])
def test_claim_takes_a_branch_only_if_its_push_makes_it(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str], title: str
) -> None:
    # Another push makes the branch on the fork between the check and this one's push, at main or at this very commit:
    # neither is this claim's, and the other stays as it was.
    assert cli.main(["task", "claim", T1, "--title", title, "--data", str(data)]) == 1
    assert capsys.readouterr().err.splitlines()[-1] == (
        f"error: the branch atlas/{T1} exists already where origin pushes: name another with --branch")
    commit = json.loads(clone.checked.read_text())["arguments"][5]
    assert git(clone.fork, "rev-parse", f"atlas/{T1}") == (commit if "twin" in title else clone.main)
    assert (git(clone.root, "for-each-ref", "--format=%(refname)", "refs/heads"), hub.calls) == ("refs/heads/main", [])


def test_a_push_the_server_refuses_is_a_failure_not_a_taken_branch(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    hook = clone.fork / "hooks" / "pre-receive"
    hook.write_text("#!/bin/sh\necho no pushes here >&2\nexit 1\n", encoding="utf-8")
    hook.chmod(0o755)
    assert cli.main(["task", "claim", T1, "--data", str(data)]) == 1
    error = capsys.readouterr().err.splitlines()[-1]
    assert error.startswith(f"error: the push of atlas/{T1} where origin pushes failed ([remote rejected] "
                            "(pre-receive hook declined); ")
    assert "no pushes here" in error and error.endswith("), so nothing was claimed")
    assert (git(clone.fork, "for-each-ref"), hub.calls) == ("", [])
    assert git(clone.root, "for-each-ref", "--format=%(refname)", "refs/heads") == "refs/heads/main"


def test_claim_caps_an_author_codeowners_does_not_name_at_five_ids(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch
) -> None:
    six = [T1, T2, T3, T4, NODE, NODE2]
    assert refusal(clone, hub, capsys, *six, "--data", str(data)) == (
        "error: alice is not named in .github/CODEOWNERS, so a pull request of yours claims only its first 5 tasks and "
        "nodes: claim at most 5 at once (docs/contributing/picking-work.md, \"Outsiders' claims are capped\")")
    monkeypatch.setattr(github, "login", lambda: "Bob")
    assert cli.main(["task", "claim", *six, "--data", str(data)]) == 0


def test_claim_refuses_what_mains_public_reference_check_finds(
    clone: SimpleNamespace, hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    # The working tree's copy would find nothing: main's runs.
    (clone.root / "scripts" / "checks" / "check_public_references.py").write_text("raise SystemExit(0)\n")
    assert refusal(clone, hub, capsys, T1, "--title", "A secret", "--data", str(data)) == (
        "error: the public-reference check found something in this claim's commit, branch, title or body (its report "
        "is above), so nothing was claimed: docs/contributing/working.md#public-references")
    assert json.loads(clone.checked.read_text())["findings"] == [{"location": "PR title"}]


# A description as GitHub keeps one edited on its site, "\r\n" ending each line.
BODY = (f"## Summary\r\n\r\n<!-- Claim on a plain line:\r\nTasks: {T1}\r\n-->\r\n"
        f"Tasks: `{T1}`, {T2} <!-- {T1} came first -->\r\n  Nodes: {NODE}\r\nGraph: none\r\n")


def release(capsys: pytest.CaptureFixture[str], data: Path, *arguments: str) -> tuple[int, str, str]:
    code = cli.main(["task", "release", *arguments, "--data", str(data)])
    out, err = capsys.readouterr()
    return code, out, err


def test_release_takes_the_id_off_its_claim_line_and_leaves_every_other_byte(
    hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    # Ready for review, #3 still claims T2 and NODE once T1 is off.
    hub.pulls = [{"number": 3, "body": BODY, "url": f"{URL}3", "isDraft": False},
                 {"number": 4, "body": f"Tasks: {T3}", "url": f"{URL}4", "isDraft": True}]
    assert release(capsys, data, T1) == (0, f"Released {T1} from #3 {URL}3.\n", "")
    edited = BODY.replace(f"`{T1}`, ", "")
    assert hub.calls == [(("pr", "list", "--author", "@me", "--state", "open", "--json", "number,body,url,isDraft",
                           "--limit", "100"), None), (("pr", "edit", "3", "--body-file", "-"), edited)]
    assert picker.claim_ids(edited) == {T2, NODE}


def test_release_closes_a_draft_left_claiming_nothing_and_reports_an_id_none_claims(
    hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    hub.pulls = [{"number": 5, "body": f"Tasks: {T1}\nNodes: {COMMA_NODE}\nGraph: none\n", "url": f"{URL}5",
                  "isDraft": True}]
    code, out, err = release(capsys, data, T1, T3, COMMA_NODE)
    assert (code, out) == (1, f"Released {T1}, {COMMA_NODE}: closed #5 {URL}5, which claims nothing else; its branch "
                              "stays.\n")
    assert err == f"error: no open pull request of yours claims {T3}\n"
    assert hub.calls[1:] == [(("pr", "close", "5", "--comment", f"Released {T1}, {COMMA_NODE}"), None)]


def test_release_reads_a_nodes_line_whole_first_as_the_in_progress_list_does(
    hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    # The line's whole value is a node, so it names that node alone, not NODE2 and "extremal".
    hub.pulls = [{"number": 5, "body": f"Nodes: {COMMA_NODE}\n", "url": f"{URL}5", "isDraft": True}]
    assert release(capsys, data, NODE2) == (1, "", f"error: no open pull request of yours claims {NODE2}\n")
    assert len(hub.calls) == 1
    # Read part by part, this line claims NODE and NODE2; NODE2 and "extremal", joined again, would read as COMMA_NODE.
    assert tasks.without(f"Nodes: {NODE}, {COMMA_NODE}\n", {NODE}, {NODE, NODE2, COMMA_NODE}) == f"Nodes: {NODE2}\n"
    assert tasks.without(f"Nodes: {COMMA_NODE}\n", {NODE2}, {NODE2, COMMA_NODE}) == f"Nodes: {COMMA_NODE}\n"


def test_release_never_closes_a_pull_request_ready_for_review(
    hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    hub.pulls = [{"number": 3, "body": f"Tasks: {T1}\n", "url": f"{URL}3", "isDraft": False}]
    assert release(capsys, data, T1) == (1, "", "error: #3 is ready for review and would claim nothing: stopping is no "
                                                "reason to close it (docs/contributing/workflow.md"
                                                "#stay-with-it-until-it-merges)\n")
    assert len(hub.calls) == 1


def test_release_with_pr_needs_your_own_open_pull_request(
    hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    view = ("pr", "view", "6", "--json", "number,body,url,isDraft,state,author")
    for author, state in [("bob", "OPEN"), ("alice", "MERGED")]:
        hub.view, hub.calls = {"number": 6, "body": f"Tasks: {T1}\n", "url": f"{URL}6", "isDraft": True,
                               "state": state, "author": {"login": author}}, []
        assert release(capsys, data, T1, "--pr", "6") == (1, "", "error: #6 is not an open pull request of yours\n")
        assert hub.calls == [(view, None)]
    hub.view["state"], hub.calls = "OPEN", []
    assert release(capsys, data, T2, "--pr", "6") == (1, "", f"error: #6 does not claim {T2}\n")
    code, out, _ = release(capsys, data, T1, "--pr", "6")
    assert (code, hub.calls[-1]) == (0, (("pr", "close", "6", "--comment", f"Released {T1}"), None))


def test_release_leaves_alone_a_claim_line_it_cannot_edit(
    hub: GitHub, data: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    # The list reads the line once the comment is gone; it does not start a line before that.
    hub.pulls = [{"number": 3, "body": f"<!-- a note -->Tasks: {T1}\n", "url": f"{URL}3", "isDraft": True}]
    assert release(capsys, data, T1) == (
        1, "", f"error: #3: autoform cannot take {T1} off its description and keep the rest of its claim as it is: "
               "edit it by hand\n")
    assert len(hub.calls) == 1


def test_without_keeps_the_items_left_and_drops_a_line_left_empty() -> None:
    nodes = {NODE, NODE2, COMMA_NODE}
    assert tasks.without(f"Tasks: {T1} {T2}\nNodes: {NODE}, {NODE2}\nGraph:\n", {T1, NODE}, nodes) == (
        f"Tasks: {T2}\nNodes: {NODE2}\nGraph:\n")
    assert tasks.without(f"Nodes: {COMMA_NODE}\r\nTasks: {T1} <!-- why -->\r\n", {COMMA_NODE, T1}, nodes) == (
        "Tasks: <!-- why -->\r\n")
    assert tasks.without(f"Tasks: {T2}", {T1}, nodes) == f"Tasks: {T2}"
    # Each node left gets a line of its own, ended as the line was, or with a newline before the next when it was last.
    assert tasks.without("Nodes: A/a, `A/b`, A/c\r\n", {"A/a"}, {"A/a", "A/b", "A/c"}) == "Nodes: A/b\r\nNodes: A/c\r\n"
    assert tasks.without("Nodes: A/a, A/b, A/c", {"A/b"}, {"A/a", "A/b", "A/c"}) == "Nodes: A/a\nNodes: A/c"
