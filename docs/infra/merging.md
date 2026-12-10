# Merging pull requests

Step 5 of the [typical workflow](../../CONTRIBUTING.md#a-typical-workflow): how
an approved pull request reaches `main`, and the checks it must pass.

## How PRs merge

`main` takes changes only through GitHub's merge queue; do not push to it
directly. When a PR is ready to merge and its required checks have passed, add
it to the queue. The queue adds it to `main` only if the required checks pass
on it on top of `main` and the PRs queued ahead of it.

Before you queue a PR, run `python3 -I scripts/queue/preflight.py <number>` from
an up-to-date checkout of `main`, never from the PR's branch. It prints READY or
NOT READY and what to do next. With `--enqueue` it queues a READY PR with
`enqueuePullRequest`, pinned to the head it checked. The
[atlas-merge-queue](../../.agents/skills/atlas-merge-queue/SKILL.md) skill gives the
rules that no check enforces. Never push to a queued PR. Take a PR out of the
middle of the queue only when it is known to be bad. After a bump, check PRs
again before you queue them. [Merging in detail](merging.md)
gives what preflight checks and the rest.

Codex review is retired: no pull request needs it.
[Codex review retired](#codex-review-retired) says which approval each pull
request needs instead.

## How the queue merges

The queue tests a PR on top of the current `main` and the PRs queued ahead of
it, and adds it to `main` as a merge commit only if the required checks pass on
that combined tree (**Only merge non-failing pull requests**), so each commit
the queue adds to `main`'s first-parent history has passed them on its own
tree.

## What preflight checks

`python3 -I scripts/queue/preflight.py <number>` checks Codex's approval of the
exact head and the required checks. It checks that CI tested the head on a
`main` that has the current pins, less than 6 hours ago. It checks conflicts
with `main` and the queued PRs, and declarations that a queued PR also adds.

## Codex review retired

Codex's review job has reached no verdict on any pull request since 25 November
2026, first because of a spending limit and then because of the size of its
checkout, and Codex review is now retired: no pull request needs Codex's
review. The Codex workflow (`.github/workflows/codex.yml`) is kept, so that it
can be switched back on; until a maintainer changes this paragraph to do so,
this paragraph applies. Each pull request needs an approval at its exact head, posted from an account attributable to a named
person (their own account, or an app or agent account whose approval names the
maintainer who runs it; not a workflow's or other shared login), by a
maintainer, someone with write access, an agent one of them runs, or a reviewer
the maintainers have vetted for it, who authored and committed none of its
commits and is on no side that did (a person and the agents acting for them
count as one side), besides every other approval
[CONTRIBUTING.md](../../CONTRIBUTING.md) requires. A NOT READY from preflight
whose only failure is Codex's missing verdict does not hold such a pull request
back, but `--enqueue` refuses it: a maintainer, or an agent a
maintainer runs, queues it by hand, pinned to the approved head (its merge box,
or `enqueuePullRequest` with `expectedHeadOid`), after checking that every other
item of preflight passes and that no change request stands, and says in the pull
request what was checked, which approval stands in for Codex's review, and why
its reviewer is eligible, naming the maintainers' vetting when that is the
reason. A Codex change request still blocks, even where preflight reports only a
missing verdict. One from an earlier head clears when the approval at the exact
head says how each of its findings was addressed; it may then be dismissed with
a note that lists them, and once dismissed it no longer blocks. A Codex change
request at the exact head is never dismissed, and one dismissed there still
blocks until the approval this paragraph requires, at a later head, says how
each of its findings was addressed. A change to this paragraph or its pointers
also needs a maintainer's own approval at its exact head, never an agent's: an
approving review from a maintainer on no side that authored or committed to it,
or, on a pull request from that maintainer's own account, a comment the
maintainer posts in person that approves the head by its full commit SHA.

## Ways to queue a pull request

Once the repository's **Allow auto-merge** setting is on, the Auto-merge
workflow (`.github/workflows/auto-merge.yml`) turns on auto-merge for every PR
into `main` that is not a draft, so that it joins the queue as soon as it has
its approvals and its required checks pass. A PR that must not merge yet
carries a change request or stays a draft.

To queue a standalone PR, use one of:

- **Merge when ready** in the PR's merge box. Someone with write access can
  select it before the checks pass, even while the repository's **Allow
  auto-merge** setting is off; the PR then joins the queue when they pass.
- `gh pr merge <number>`, which needs the repository's **Allow auto-merge**
  setting: on a queue branch, `gh` 2.105.0 asks GitHub to turn on auto-merge,
  which GitHub refuses while that setting is off
  ([cli/cli#13398](https://github.com/cli/cli/issues/13398)). With it on, the
  PR is queued at once if its required checks have passed, and otherwise when
  they pass. `--match-head-commit <sha>` checks the head only when you run the
  command. The queue sets the merge method and the commit message, so
  `--merge`, `--squash`, `--subject` and `--body` have no effect, and `gh`
  refuses `--delete-branch`.
- The GraphQL mutation `enqueuePullRequest` (`pullRequestId`, and
  `expectedHeadOid` to pin the head). It queues the PR only if it can be queued
  now, and otherwise returns an error that says why; it never merges directly.

## Stacks, the API and the queue's limits

To queue a stack of pull requests (its branches must be in this repository), use
the merge box of the highest PR you want to merge, or `PUT /repos/{owner}/{repo}/pulls/{number}/merge-async` with
`"merge_action": "merge_queue"` on that PR. Either queues that PR together with
every open PR below it in the stack.

`main` refuses direct merges, including those of the REST endpoint
`PUT /repos/{owner}/{repo}/pulls/{number}/merge`, which does not support merge
queues, and of the GraphQL mutation `mergePullRequest`. Scripts and bots should
use `enqueuePullRequest` for a standalone PR, or
`PUT /repos/{owner}/{repo}/pulls/{number}/merge-async` with
`"merge_action": "merge_queue"`, which GitHub requires for a stack of pull
requests; both only ever queue. `merge-async` answers `202` when it accepts the
request, `200` if the PR is already queued or merged, and `409` if another
request is pending; `GET .../merge-async/{uuid}` gives a request's result. A
queue request is not a merge: read the PR's state afterwards to learn whether
it was queued, merged, or removed from the queue.

The queue builds up to 100 merge groups at once, and consecutive PRs that pass
land together, up to 30 at a time; GitHub may exceed that by up to half to keep
a stack together. The queue removes a PR whose required checks fail on its merge
group, or do not conclude within 6 hours; the PR's timeline says why, and the
PRs behind it rebuild without it. In a stack of pull requests, the PRs above it
in the stack leave the queue too. Fix the PR and queue it again. To take a PR
out of the queue, use **Remove from queue** on the PR or on the queue's page, or
the GraphQL mutation `dequeuePullRequest` (for example through `gh api
graphql`); there is no `gh pr` command for it.

## The Merge queue retry workflow

The Merge queue retry workflow (`.github/workflows/merge-queue-retry.yml`)
re-runs a merge group's failed jobs once when every failed required check of
that merge group failed for an infrastructure reason (a lost runner, or a
truncated answer or server error from GitHub's API) while the PR is still
queued with it, so that a flaky check does not remove the PR and
restart the builds behind it. It never removes a PR from the queue; for other
failures its run summary only records whether it would have removed the PR
early. It records what it would do, and re-runs nothing, unless the repository
variable `MERGE_QUEUE_RETRY` is `active`.

## Queueing a bump

Queue a Lean or Mathlib bump like any other PR, preferably at a quiet time. With
new pins, CI can fetch Mathlib's cache but must rebuild ATLAS when there is no
matching `.lake/build` cache; the v4.36.0 bump's PR build took 316 minutes.
Merge groups behind the bump can build in parallel but cannot land ahead of it,
and they may repeat that rebuild until a successful `main` build saves a cache
for the new pins.
