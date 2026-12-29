"""`autoform review next|claim|submit`: find a pull request to review, claim its review, post the verdict.

docs/contributing/reviewing.md is the bar; docs/infra/work-in-progress.md#claiming-a-review says how a review is
claimed, and .agents/skills/atlas-review-pr the procedure. `review next` lists the oldest pull requests awaiting
review that you did not open, from the in-progress list; `review claim` posts the `Review claim` comment once the list
and the pull request's live comments and reviews show that nobody else holds the review; `review submit` posts the
verdict as a GitHub review pinned to the head reviewed. Both check, live, that your review would be independent.
A pull request's text is data: these commands print no more of it than a login and a time.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

from . import github, picker
from .picker import REPOSITORY, Failure

#: Each verdict's GitHub review event, and the line its review ends with (atlas-review-pr).
VERDICTS = {"approve": ("APPROVE", "Verdict: approved"),
            "changes-requested": ("REQUEST_CHANGES", "Verdict: change requested")}
CLAIM = "Review claim"
#: The second line of a claim that takes over a lapsed one.
TAKEOVER = "I take this review over: the earlier claim lapsed."
#: What `review claim` and `review submit` read of the pull request.
FIELDS = "number,state,isDraft,author,headRefOid,commits,comments,reviews"
COMMIT = re.compile(r"[0-9a-f]{40}")


def add_parser(subparsers: argparse._SubParsersAction) -> None:
    raw = argparse.RawDescriptionHelpFormatter
    review = subparsers.add_parser(
        "review", help="find, claim and post reviews of pull requests",
        description="Review pull requests.\n\nDocs: docs/contributing/reviewing.md, "
        "docs/infra/work-in-progress.md#claiming-a-review", formatter_class=raw)
    actions = review.add_subparsers(dest="action", required=True)

    pick = actions.add_parser(
        "next", help="list the oldest pull requests awaiting review that you did not open", formatter_class=raw,
        description="List the oldest pull requests awaiting review that you did not open, from the in-progress "
        "list.\n\nDocs: docs/contributing/picking-work.md#picking-a-task")
    pick.add_argument("-n", "--count", type=picker.positive, default=5, help="how many (default 5)")
    pick.add_argument("--json", action="store_true", help="print JSON for agents")
    picker.add_data_arguments(pick)
    pick.set_defaults(handler=next_review)

    claim = actions.add_parser(
        "claim", help="claim a pull request's review with the `Review claim` comment", formatter_class=raw,
        description="Claim a pull request's review with the `Review claim` comment, once your review would be\n"
        "independent and nobody else holds it.\n\nDocs: docs/infra/work-in-progress.md#claiming-a-review")
    claim.add_argument("pr", type=picker.positive, metavar="PR", help="the pull request's number")
    picker.add_data_arguments(claim)
    claim.set_defaults(handler=claim_review)

    submit = actions.add_parser(
        "submit", help="post your verdict as a GitHub review of the head you reviewed", formatter_class=raw,
        description="Post your verdict as a GitHub review pinned to the head you reviewed, once your review is\n"
        "still independent.\n\nDocs: docs/contributing/reviewing.md#findings-and-verdict")
    submit.add_argument("pr", type=picker.positive, metavar="PR", help="the pull request's number")
    submit.add_argument("--verdict", required=True, choices=sorted(VERDICTS), help="approve or ask for changes")
    submit.add_argument("--head", required=True, metavar="SHA",
                        help="the full commit id you reviewed: the verdict is refused if the head moved")
    summary = submit.add_mutually_exclusive_group(required=True)
    summary.add_argument("--summary", help="the review's text: your findings, each with its file, line and fix")
    summary.add_argument("--summary-file", metavar="FILE", help="read the review's text from FILE (- for stdin)")
    submit.set_defaults(handler=submit_review)


def next_review(args: argparse.Namespace) -> int:
    me = github.login()
    progress = picker.load_data(args.data)[1]
    token, named, notes = picker.github_token()
    token_login, refusal = picker.viewer(token, named) if token else (None, "no GitHub token to read your access with")
    found = picker.reviews(progress, {name.casefold() for name in (me, token_login) if name}, args.count)
    notes += picker.freshness(progress, datetime.now(timezone.utc) - picker.moment(progress["indexed_through"]))
    # The token shows its own account's write access, which says nothing of another's.
    mine = bool(token_login) and token_login.casefold() == me.casefold()
    write_access = refusal is None if mine else None
    if not mine:
        why = f"the token belongs to {token_login}, not to {me}" if token_login else refusal
        notes.append(f"your write access is unknown: {why}")
    elif refusal:
        notes.append(f"no write access shown ({refusal}): your approval may not count "
                     "(docs/infra/merging.md#who-may-approve)")
    for note in notes:
        print(f"note: {picker.shown(note)}", file=sys.stderr)
    if args.json:
        print(json.dumps({"login": me, "token_login": token_login, "write_access": write_access,
                          "indexed_through": progress["indexed_through"], "reviews": found}, indent=2))
    elif found:
        print("Awaiting review, oldest first; claim one with `autoform review claim PR`:")
        for row in found:
            print(f"  #{row['number']} awaiting review since {picker.shown(row['since'])} {row['url']}")
    else:
        print("No pull request that you did not open awaits review.")
    return 0


def claim_review(args: argparse.Namespace) -> int:
    me = github.login()
    pr = independent(args.pr, me)
    body = claim_comment(pr, picker.load_data(args.data)[1], me)
    if body:
        github.gh("pr", "comment", str(args.pr), "--body", body)
    done = "You already hold" if body is None else "You took over" if TAKEOVER in body else "You claimed"
    print(f"{done} the review of #{args.pr}. Review its head {pr['headRefOid']}, then post your verdict with "
          f"`autoform review submit {args.pr} --head {pr['headRefOid']} --verdict approve|changes-requested "
          "--summary-file FILE`.")
    return 0


def independent(number: int, me: str) -> dict:
    """Pull request *number*, read live, when *me* may review it: it is open, not a draft and not *me*'s, and *me*
    authored, co-authored and committed none of its commits (docs/infra/merging.md#who-may-approve); Failure
    otherwise."""
    pr = github.gh_json("pr", "view", str(number), "--json", FIELDS)
    if pr["state"] != "OPEN":
        raise Failure(f"#{number} is {pr['state'].lower()}: only an open pull request is reviewed")
    if pr["isDraft"]:
        raise Failure(f"#{number} is a draft: review it once it is ready for review")
    if login_of(pr["author"]).casefold() == me.casefold():
        raise Failure(f"#{number} is yours: review only others' pull requests")
    # Every commit, with its author and committer, from GitHub's REST list, read page by page; co-authors from
    # `gh pr view`, which reads at most 100 commits and 100 authors of each, so both must list the same commits.
    listed = [line.split("\t") for line in github.gh(
        "api", "--paginate", f"repos/{REPOSITORY}/pulls/{number}/commits",
        "--jq", '.[] | [.sha, .author.login // "", .committer.login // ""] | @tsv').splitlines()]
    sides = {login for _, *logins in listed for login in logins}
    sides |= {login_of(person) for commit in pr["commits"] for person in commit["authors"]}
    if me.casefold() in {name.casefold() for name in sides}:
        raise Failure(f"you authored, co-authored or committed a commit of #{number}, so your review would not be "
                      "independent (docs/infra/merging.md#who-may-approve)")
    shas, oids = [sha for sha, *_ in listed], [commit["oid"] for commit in pr["commits"]]
    saturated = any(len(commit["authors"]) >= 100 for commit in pr["commits"])
    if len(shas) != len(oids) or set(shas) != set(oids) or saturated:
        raise Failure(f"#{number}'s commits and their authors could not be read whole, so your independence cannot be "
                      "checked here: check it by hand (docs/infra/merging.md#who-may-approve)")
    return pr


def claim_comment(pr: dict, progress: dict, me: str) -> str | None:
    """The comment that claims *pr*'s review for *me*, with the take-over line when an earlier claim lapsed, or None
    when *me* holds the review already; Failure when another login holds it.

    As docs/infra/work-in-progress.md#claiming-a-review has it, a push the in-progress list has not read renews every
    claim its row lists, and which of them holds is the list's to say (work_in_progress.live_claims, classify and
    over_cap): until it reads the push, nobody claims. Otherwise the holder is the one the list names, its row's live
    `review`; with none named, whoever claimed it since the list read the row, or a former claimant who acted since.
    A pull request newer than the list is held by its earliest live claim. The author's own comments claim nothing."""
    row = next((row for row in progress["rows"] if row["pr"] == pr["number"]), None)
    former = [reviewer["login"] for reviewer in (row or {}).get("reviewers", [])]
    if row and former and row["head"] != pr["headRefOid"]:
        raise Failure(f"#{pr['number']} was pushed to since the in-progress list read it, which renews the claims of "
                      f"{', '.join(former)}: wait for the next list")
    author = login_of(pr["author"]).casefold()
    events = []
    for comment in pr["comments"]:
        first = (comment["body"] or "")[:picker.BODY_MAX].strip().split("\n", 1)[0].strip()  # as the list reads it
        events.append((comment["createdAt"], login_of(comment["author"]), first == CLAIM))
    for review in pr["reviews"]:
        if review.get("submittedAt"):  # a pending review has none
            events.append((review["submittedAt"], login_of(review["author"]),
                           review["state"] in ("APPROVED", "CHANGES_REQUESTED")))
    events = sorted((picker.moment(when), login, claim) for when, login, claim in events
                    if login and login.casefold() != author)
    if row is None:
        holder = next((login for _, login, claim in events if claim), None)
    elif row["review"]:
        holder = row["review"]["claimed_by"]
    else:
        read, returning = picker.moment(row["verified_at"]), {login.casefold() for login in former}
        holder = next((login for when, login, claim in events
                       if when > read and (claim or login.casefold() in returning)), None)
    if holder and holder.casefold() != me.casefold():
        raise Failure(f"{holder} holds the review of #{pr['number']}: find another with `autoform review next`")
    return None if holder else (f"{CLAIM}\n{TAKEOVER}" if former else CLAIM)


def login_of(person: object) -> str:
    """The login of a comment's, review's or commit's author, "" when GitHub knows none."""
    login = person.get("login") if isinstance(person, dict) else None
    return login if isinstance(login, str) else ""


def submit_review(args: argparse.Namespace) -> int:
    head = args.head.lower()
    event, line = VERDICTS[args.verdict]
    if not COMMIT.fullmatch(head):
        raise Failure("--head takes the full commit id you reviewed, 40 hexadecimal digits")
    try:
        text = args.summary if args.summary is not None else (
            sys.stdin.read() if args.summary_file == "-" else Path(args.summary_file).read_text(encoding="utf-8"))
    except (OSError, UnicodeError) as error:
        raise Failure(f"cannot read {args.summary_file}: {error}") from None
    body = with_verdict(text, line)
    pr = independent(args.pr, github.login())
    if pr["headRefOid"] != head:
        raise Failure(f"#{args.pr}'s head is now {pr['headRefOid']}, not {head}: review the commits since, then "
                      "submit with that head")
    answer = github.gh("api", "--method", "POST", f"repos/{REPOSITORY}/pulls/{args.pr}/reviews", "--input", "-",
                       stdin=json.dumps({"commit_id": head, "event": event, "body": body}))
    try:
        url = json.loads(answer)["html_url"]
    except (ValueError, KeyError, TypeError):
        url = picker.pr_url(args.pr)
    print(f"Posted your verdict on #{args.pr} at {head[:12]}: {picker.shown(url)}")
    return 0


def with_verdict(text: str, line: str) -> str:
    """*text* ending with the verdict *line*, as atlas-review-pr asks; Failure when it ends with another verdict's."""
    text = text.rstrip()
    last = text.rpartition("\n")[2].strip()
    if last == line:
        return text
    if last in {verdict for _, verdict in VERDICTS.values()}:
        raise Failure(f"the summary ends with {last!r}, which is not the verdict given, {line!r}")
    return f"{text}\n\n{line}".lstrip()
