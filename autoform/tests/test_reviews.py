"""`autoform review next|claim|submit`, on fixture lists with gh mocked: what is offered, who holds a review, whether a
review would be independent, and the review posted. Nothing reaches the network."""

from __future__ import annotations

import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from autoform_cli import __main__ as cli, github, picker
from tests.in_progress_fixture import ago, row, write

HEAD = "b" * 40
COMMITS = ("api", "--paginate", f"repos/{picker.REPOSITORY}/pulls/7/commits",
           "--jq", '.[] | [.sha, .author.login // "", .committer.login // ""] | @tsv')
#: A pull request of 101 commits of bob's: what `gh pr view` lists of them, the first 100, and GitHub's whole list.
SHAS = [f"{n:040x}" for n in range(1, 102)]
VIEWED = [{"oid": sha, "authors": [{"login": "bob"}]} for sha in SHAS[:100]]
LISTED = [(sha, "bob", "bob") for sha in SHAS]
UNREAD = "#7's commits and their authors could not be read whole"
TAKEN_OVER = "Review claim\nI take this review over: the earlier claim lapsed."


def _comment(login: str, body: str, when: str) -> dict:
    return {"author": {"login": login}, "body": body, "createdAt": when}


# Alice claimed #7's review three days ago, let it lapse, and Carol took it over a day ago.
ALICE, CAROL = _comment("alice", "Review claim", ago(days=3)), _comment("carol", TAKEN_OVER, ago(days=1))
FORMER = [{"login": "alice", "claimed": ago(days=3), "acted": ago(days=3), "verdict": None, "at": None}]
CAROL_HOLDS = {"review": {"claimed_by": "carol", "verdict": None, "at": None}, "reviewers": FORMER + [
    {"login": "carol", "claimed": ago(days=1), "acted": ago(days=1), "verdict": None, "at": None}]}


@pytest.fixture
def gh(monkeypatch: pytest.MonkeyPatch) -> SimpleNamespace:
    """gh logged in as `login`, dave: `pr view` describes bob's pull request 7 (`pr`), and GitHub's list of its commits
    gives each one's sha, author and committer (`commits`); each other call is recorded in `calls`, with its input,
    and answered with `answer`."""
    state = SimpleNamespace(login="dave", commits=[(HEAD, "bob", "bob")], listed=[], calls=[], answer="", pr={
        "number": 7, "state": "OPEN", "isDraft": False, "author": {"login": "bob"}, "headRefOid": HEAD,
        "commits": [{"oid": HEAD, "authors": [{"login": "bob", "name": "Bob", "email": "bob@example.invalid"}]}],
        "comments": [], "reviews": []})

    def run(*args: str, stdin: str | None = None) -> str:
        if args == COMMITS:
            state.listed.append(args)
            return "".join("\t".join(commit) + "\n" for commit in state.commits)
        state.calls.append((args, stdin))
        return state.answer

    monkeypatch.setattr(github, "login", lambda: state.login)
    monkeypatch.setattr(github, "gh_json", lambda *args: state.pr)
    monkeypatch.setattr(github, "gh", run)
    return state


def _token(monkeypatch: pytest.MonkeyPatch, refusal: str | None, login: str = "dave") -> None:
    """A token of *login*'s account, and *refusal* as why it shows no write access (None: it shows some)."""
    monkeypatch.setattr(picker, "github_token", lambda: ("token", None, []))
    monkeypatch.setattr(picker, "viewer", lambda token, named: (login, refusal))


def _claim(tmp_path: Path, *rows: dict) -> int:
    return cli.main(["review", "claim", "7", "--data", str(write(tmp_path / "data", list(rows)))])


def test_review_next_lists_the_oldest_pull_requests_you_did_not_open(gh, tmp_path: Path, monkeypatch,
                                                                     capsys) -> None:
    _token(monkeypatch, None)
    data = str(write(tmp_path / "data", [
        row(3, "awaiting-review", author="carol", created=ago(days=3)), row(1, "awaiting-review", author="dave"),
        row(2, "awaiting-review", author="bob", created=ago(days=4)), row(4, "ongoing-review", author="erin")]))

    assert cli.main(["review", "next", "--data", data]) == 0
    out, err = capsys.readouterr()
    assert out.splitlines() == ["Awaiting review, oldest first; claim one with `autoform review claim PR`:",
                                f"  #2 awaiting review since {ago(hours=2)} {picker.pr_url(2)}",
                                f"  #3 awaiting review since {ago(hours=3)} {picker.pr_url(3)}"]
    assert err == ""

    assert cli.main(["review", "next", "--data", data, "--json", "-n", "1"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert (report["login"], report["token_login"], report["write_access"]) == ("dave", "dave", True)
    assert [row["number"] for row in report["reviews"]] == [2]


NO_WRITE = "GitHub shows no write access to upstream ATLAS for this account"


@pytest.mark.parametrize(("token", "write_access", "note"), [
    (("dave", NO_WRITE), False,
     f"no write access shown ({NO_WRITE}): your approval may not count (docs/infra/merging.md#who-may-approve)"),
    # Another account's token shows nothing of dave's access, nor does no token at all.
    (("erin", None), None, "your write access is unknown: the token belongs to erin, not to dave"),
    (None, None, "your write access is unknown: no GitHub token to read your access with"),
])
def test_review_next_says_what_the_token_shows_of_your_write_access(gh, tmp_path: Path, monkeypatch, capsys,
                                                                    token: tuple | None, write_access: bool | None,
                                                                    note: str) -> None:
    if token:
        _token(monkeypatch, token[1], login=token[0])
    else:
        monkeypatch.setattr(picker, "github_token", lambda: (None, None, []))
    data = str(write(tmp_path / "data", [row(2, "awaiting-review", author="bob")]))

    assert cli.main(["review", "next", "--data", data, "--json"]) == 0

    out, err = capsys.readouterr()
    assert err == f"note: {note}\n"
    report = json.loads(out)
    assert (report["token_login"], report["write_access"]) == (token and token[0], write_access)
    assert [row["number"] for row in report["reviews"]] == [2]


def test_review_next_with_nothing_to_review_says_so(gh, tmp_path: Path, monkeypatch, capsys) -> None:
    _token(monkeypatch, None)

    assert cli.main(["review", "next", "--data", str(write(tmp_path / "data", [row(1, "awaiting-review",
                                                                                     author="dave")]))]) == 0

    assert capsys.readouterr().out == "No pull request that you did not open awaits review.\n"


def test_review_claim_posts_the_claim_comment(gh, tmp_path: Path, capsys) -> None:
    # Neither a remark that mentions a claim, nor the author's own claim line, nor a review with no verdict claims.
    gh.pr["comments"] = [_comment("carol", "A remark.\nReview claim", ago(hours=1)),
                         dict(ALICE, author={"login": "bob"})]
    gh.pr["reviews"] = [{"author": {"login": "carol"}, "state": "COMMENTED", "submittedAt": ago(hours=1)}]

    assert _claim(tmp_path) == 0  # #7 is newer than the list

    assert gh.calls == [(("pr", "comment", "7", "--body", "Review claim"), None)]
    assert gh.listed == [COMMITS]
    assert capsys.readouterr().out.startswith(f"You claimed the review of #7. Review its head {HEAD}, then post")


@pytest.mark.parametrize(("change", "rows", "message"), [
    ({"state": "CLOSED"}, [], "#7 is closed: only an open pull request is reviewed"),
    ({"isDraft": True}, [], "#7 is a draft"),
    ({"author": {"login": "Dave"}}, [], "#7 is yours"),
    ({"commits": [{"oid": HEAD, "authors": [{"login": "bob"}, {"login": "dave"}]}]}, [],
     "you authored, co-authored or committed a commit of #7"),
    ({"listed": [(HEAD, "bob", "dave")]}, [], "you authored, co-authored or committed a commit of #7"),
    # Commit 101, which only GitHub's paginated list shows, is dave's.
    ({"commits": VIEWED, "listed": LISTED[:100] + [(SHAS[100], "dave", "bob")]}, [],
     "you authored, co-authored or committed a commit of #7"),
    # Unless both lists hold the same commits, and no commit fills gh's 100 authors, some went unread.
    ({"commits": VIEWED, "listed": LISTED}, [], UNREAD),
    ({"commits": VIEWED[:2], "listed": LISTED[:1]}, [], UNREAD),
    ({"commits": VIEWED[:2], "listed": [LISTED[0], LISTED[2]]}, [], UNREAD),
    ({"commits": [{"oid": HEAD, "authors": [{"login": f"coauthor{n}"} for n in range(100)]}]}, [], UNREAD),
    # Newer than the list: the earliest live claim holds.
    ({"comments": [ALICE, CAROL]}, [], "alice holds the review of #7"),
    # The list names the holder.
    ({"comments": [ALICE, CAROL]}, [row(7, "ongoing-review", author="bob", head=HEAD, **CAROL_HOLDS)],
     "carol holds the review of #7"),
    # The list names none, but someone claimed since it read the row, or a former claimant came back.
    ({"comments": [_comment("erin", "Review claim", ago(minutes=5))]}, [row(7, "awaiting-review", author="bob")],
     "erin holds the review of #7"),
    ({"comments": [ALICE, _comment("alice", "Still on it.", ago(minutes=5))]},
     [row(7, "awaiting-review", author="bob", reviewers=FORMER, head=HEAD)], "alice holds the review of #7"),
    # A push the list has not read renews the claims it shows lapsed.
    ({"comments": [ALICE]}, [row(7, "awaiting-review", author="bob", reviewers=FORMER)],
     "#7 was pushed to since the in-progress list read it, which renews the claims of alice: wait for the next list"),
    ({"comments": [ALICE, CAROL]}, [row(7, "ongoing-review", author="bob", **CAROL_HOLDS)],
     "#7 was pushed to since the in-progress list read it, which renews the claims of alice, carol: wait for the"),
])
def test_review_claim_refuses(gh, tmp_path: Path, capsys, change: dict, rows: list[dict], message: str) -> None:
    gh.commits = change.get("listed", gh.commits)
    gh.pr.update({key: value for key, value in change.items() if key != "listed"})

    assert _claim(tmp_path, *rows) == 1

    assert f"error: {message}" in capsys.readouterr().err
    assert gh.calls == []


# Alice holds three other live reviews, claimed before her claim on #7: the most the list counts for a login that
# CODEOWNERS does not name, so it would not count her claim on #7 (over_cap).
CAPPED = [row(n, "ongoing-review", author="erin", review={"claimed_by": "alice", "verdict": None, "at": None},
              reviewers=[{"login": "alice", "claimed": ago(days=4), "acted": ago(hours=1), "verdict": None,
                          "at": None}]) for n in (8, 9, 10)]
PUSHED = "error: #7 was pushed to since the in-progress list read it, which renews the claims of alice, carol"


@pytest.mark.parametrize(("head", "login", "code", "said"), [
    # Alice's lapsed claim stops nobody: Carol, who took the review over, holds it (and dave is refused, above).
    (HEAD, "carol", 0, "You already hold the review of #7."),
    # A push the list has not read renews both claims, and which holds is the list's to say: both wait for it, even
    # when Alice's other reviews would leave the review to Carol.
    ("a" * 40, "alice", 1, PUSHED),
    ("a" * 40, "carol", 1, PUSHED),
])
def test_review_claim_after_a_take_over(gh, tmp_path: Path, capsys, head: str, login: str, code: int, said: str) -> None:
    gh.login, gh.pr["comments"] = login, [ALICE, CAROL]

    assert _claim(tmp_path, row(7, "ongoing-review", author="bob", head=head, **CAROL_HOLDS), *CAPPED) == code

    assert said in "".join(capsys.readouterr())
    assert gh.calls == []


def test_review_claim_takes_over_a_claim_the_list_shows_lapsed_at_the_live_head(gh, tmp_path: Path, capsys) -> None:
    gh.pr["comments"] = [ALICE]

    assert _claim(tmp_path, row(7, "awaiting-review", author="bob", reviewers=FORMER, head=HEAD)) == 0

    assert gh.calls == [(("pr", "comment", "7", "--body", TAKEN_OVER), None)]
    assert capsys.readouterr().out.startswith("You took over the review of #7.")


def test_review_submit_posts_one_review_pinned_to_the_head(gh, capsys) -> None:
    gh.answer = json.dumps({"id": 1, "html_url": f"{picker.pr_url(7)}#pullrequestreview-1"})

    assert cli.main(["review", "submit", "7", "--verdict", "approve", "--head", HEAD,
                     "--summary", "No findings.\n"]) == 0

    [(args, stdin)] = gh.calls
    assert args == ("api", "--method", "POST", "repos/facebookresearch/atlas-lean/pulls/7/reviews", "--input", "-")
    assert json.loads(stdin) == {"commit_id": HEAD, "event": "APPROVE", "body": "No findings.\n\nVerdict: approved"}
    assert len(gh.listed) == 1  # independence checked again, live
    assert capsys.readouterr().out == (
        f"Posted your verdict on #7 at {HEAD[:12]}: {picker.pr_url(7)}#pullrequestreview-1\n")


def test_review_submit_requests_changes_with_a_summary_file(gh, tmp_path: Path) -> None:
    summary = tmp_path / "review.md"
    summary.write_text("1. A.lean:3: the hypothesis is unused; drop it.\n\nVerdict: change requested\n",
                       encoding="utf-8")

    assert cli.main(["review", "submit", "7", "--verdict", "changes-requested", "--head", HEAD.upper(),
                     "--summary-file", str(summary)]) == 0

    [(_, stdin)] = gh.calls
    assert json.loads(stdin) == {"commit_id": HEAD, "event": "REQUEST_CHANGES", "body": (
        "1. A.lean:3: the hypothesis is unused; drop it.\n\nVerdict: change requested")}


@pytest.mark.parametrize(("change", "options", "message"), [
    ({"headRefOid": "c" * 40}, [], f"#7's head is now {'c' * 40}, not {HEAD}"),
    ({"state": "MERGED"}, [], "#7 is merged: only an open pull request is reviewed"),
    ({"isDraft": True}, [], "#7 is a draft"),
    ({"listed": [(HEAD, "dave", "bob")]}, [], "you authored, co-authored or committed a commit of #7"),
    ({}, ["--head", HEAD[:12]], "--head takes the full commit id you reviewed"),
    ({}, ["--summary", "Fine.\nVerdict: change requested"],
     "the summary ends with 'Verdict: change requested', which is not the verdict given, 'Verdict: approved'"),
])
def test_review_submit_refuses(gh, capsys, change: dict, options: list[str], message: str) -> None:
    gh.commits = change.get("listed", gh.commits)
    gh.pr.update({key: value for key, value in change.items() if key != "listed"})

    assert cli.main(["review", "submit", "7", "--verdict", "approve", "--head", HEAD, "--summary", "Fine.",
                     *options]) == 1

    assert f"error: {message}" in capsys.readouterr().err
    assert gh.calls == []
