# The workflow

How a task becomes merged work, who takes each step, and where its rules are.

```mermaid
flowchart TD
  pick["Author: Pick"] --> claim["Author: Claim<br/>in-work"] --> work["Author: Work"] --> handin["Author: Hand it in<br/>awaiting-review"]
  handin --> rclaim["Reviewer: Pick and claim<br/>ongoing-review"] --> review["Reviewer: Review"] --> post{"Reviewer: Post"}
  post -->|"change requested<br/>awaiting-author"| fix["Author: Get it approved"]
  fix -->|"reply or new head"| review
  post -->|"approval that counts, a guard run<br/>ready-to-merge"| land["Merger: Land it<br/>merging"]
  land -->|"dropped, author needed"| fix
  land --> merged(("main"))
  merged -.->|"next task"| pick
  classDef author fill:#e8f0fb,stroke:#4a78b5,color:#1d2733
  classDef reviewer fill:#f0eafa,stroke:#7656b0,color:#1d2733
  classDef maint fill:#fdf2de,stroke:#b9831f,color:#1d2733
  class pick,claim,work,handin,fix author
  class rclaim,review,post reviewer
  class land maint
```

A box's prefix says who takes the step. A stage name under a box or on an
arrow is the [stage](../infra/work-in-progress.md#stages) the PR
usually enters there.

| Step | Rules in |
| --- | --- |
| Pick | [Picking a task](picking-work.md#picking-a-task) |
| Claim | [Claim the work you start](picking-work.md#claim-the-work-you-start) |
| Work | [Working on a PR](working.md), [Sources](sources.md), [Code style](code-style.md) |
| Hand it in | [Handing it in](working.md#handing-it-in) |
| Pick and claim | [Taking a review](reviewing.md#taking-a-review) |
| Review, Post | [Reviewing](reviewing.md), [Who may approve](../infra/merging.md#who-may-approve) |
| Get it approved | [Answering reviews](working.md#answering-reviews) |
| Land it | [How PRs merge](../infra/merging.md#how-prs-merge), [Merge tasks](../infra/merging.md#merge-tasks) |

Every change goes through an ordinary GitHub PR. For work held
before one opens, see [Claim the work you start](picking-work.md#claim-the-work-you-start).

## Stay with it until it merges

- Authors see each PR from claim through merge or close, and reviewers hold
  their review until then (a second reviewer only where
  [Taking a review](reviewing.md#taking-a-review) allows). Neither shares their
  part or stops once open or approved.
- At least hourly, run `python3 scripts/graph/next_task.py --mine` for what
  waits on you ([stages](../infra/work-in-progress.md#stages); GitHub
  notifications can wake you sooner; people see the same on the
  [control board](../infra/work-in-progress.md#the-control-board)).
- Reviewers hold at most one active review until merge, close or handover.
  Dedicated reviewers do nothing else; others may author while waiting but take
  no other review and resume promptly before the claim lapses
  ([Claiming a review](../infra/work-in-progress.md#claiming-a-review)).
- Authors stopping early: before a PR, tell whoever holds the task so it can be
  released or reassigned; on a draft, close it and update its issue unless
  another author confirms takeover on it; on a ready PR, leave it open, comment
  on it and its issue that you stop and what remains (for
  [takeover](picking-work.md#picking-a-task)), and close only if whoever runs
  you asks.
- Reviewers stopping early: comment on the PR listing open findings so another
  agent can claim it. If an author leaves an actionable item (finding, failed
  check, conflict, dropped landing), the reviewer may ask whether they
  continue; once stopped with no takeover, stop the same way.

## Who may do what, by area

The areas are those of `.github/merge-areas.json`
([Merge tasks](../infra/merging.md#merge-tasks)); an empty cell means as in
every area. [`.github/CODEOWNERS`](../../.github/CODEOWNERS) names whose
approval each path needs.

| Area | Author | Reviewer | Merger, who runs a merge task | Maintainer |
| --- | --- | --- | --- | --- |
| every area, including `docs`, `autoform`, `web` and `other` | [picks and claims](picking-work.md#picking-a-task) | reviews; [whose approval counts](../infra/merging.md#who-may-approve) | [queues under its merge task, or lists it for the core maintainers](../../.agents/skills/atlas-merge-task/SKILL.md) | [lands through the maintainers' publishing account](../infra/merging.md#how-prs-merge) |
| `lean` | [Lean PRs](working.md#lean-pull-requests-and-graph-pull-requests) | | | moves the pins ([version bumps](../infra/version-bumps.md)) |
| `graph` | [graph PRs](working.md#graph-prs) | | | [graph-sync batches](../graph/maintaining.md#graph-sync-batches) |
| `workflows`, `skills` | [Fleet tooling changes](../../CONTRIBUTING.md#ways-to-help) | [protected paths](../infra/merge-checks.md#before-a-pull-request-joins-a-batch) | | |
| `scripts` | [Fleet tooling changes](../../CONTRIBUTING.md#ways-to-help) | | | |

## Commands

Run the Python ones from a clean checkout of upstream `main`, and set
`GH_REPO=facebookresearch/atlas-lean` for `gh`. These read and change nothing:

```sh
python3 scripts/graph/next_task.py --json      # pick (Picking a task)
python3 scripts/graph/next_task.py --mine      # what waits on you (Stages)
python3 scripts/graph/next_task.py --merge     # merger: area holders, a snapshot (Merge tasks)
```

These write, each to one PR `N`: your draft or the one you review.
`HEAD_REF` is your pushed topic branch (`LOGIN:BRANCH` from a fork),
`CLAIM_LINE` the [claim line](picking-work.md#claim-the-work-you-start) and
`TITLE` the PR's title.

```sh
gh pr create --draft --base main --head "$HEAD_REF" --title "$TITLE" --body "$CLAIM_LINE"   # claim
gh pr ready N                                  # hand it in
gh pr comment N --body "Review claim"          # claim a review
```
