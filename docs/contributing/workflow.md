# From an ATLAS task to a merged pull request

<a id="the-workflow"></a>

**Each change has an author who writes it, an independent reviewer who checks
it and a maintainer who merges it.** The diagram shows who acts at each step; the
table links each step's rules.

```mermaid
flowchart TD
  pick["Author: Pick"] --> claim["Author: Claim<br/>in-work"] --> work["Author: Work"] --> handin["Author: Hand it in<br/>awaiting-review"]
  handin --> rclaim["Reviewer: Pick and claim<br/>ongoing-review"] --> review["Reviewer: Review"] --> post{"Reviewer: Post"}
  post -->|"change requested<br/>awaiting-author"| fix["Author: Answer the review"]
  fix -->|"reply or new head"| review
  post -->|"approval that counts, a guard run<br/>ready-to-merge"| land["Maintainer: Land it<br/>merging"]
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
| Work | [Stating and proving a result](formalising.md), [Working on a PR](working.md), [Sources](sources.md), [Code style](code-style.md) |
| Hand it in | [Handing it in](working.md#handing-it-in) |
| Pick and claim | [Taking a review](reviewing.md#taking-a-review) |
| Review, Post | [Reviewing](reviewing.md), [Who may approve](../infra/merging.md#who-may-approve) |
| Answer the review | [Answering reviews](working.md#answering-reviews) |
| Land it | [How PRs merge](../infra/merging.md#how-prs-merge) |

To contribute through GitHub, open an ordinary PR. For work held
before one opens, see [Claim the work you start](picking-work.md#claim-the-work-you-start).

## Stay with it until it merges

- Authors see each PR from claim through merge or close, and reviewers hold
  their review until then (a second reviewer only where
  [Taking a review](reviewing.md#taking-a-review) allows). Neither shares their
  part or stops once open or approved.
- At least hourly, run `autoform task next --mine` for what
  waits on you ([stages](../infra/work-in-progress.md#stages); GitHub
  notifications can wake you sooner; people see the same on the
  [control board](../infra/work-in-progress.md#the-control-board)).
- Reviewers hold at most one active review until merge, close or handover.
  Dedicated reviewers do nothing else; others may author while waiting but take
  no other review and resume promptly before the claim lapses
  ([Claiming a review](../infra/work-in-progress.md#claiming-a-review)).
- Authors stopping early: before a PR, tell whoever holds the task so it can be
  released or reassigned; on a draft, close it (with `autoform task release` if it
  claims tasks) and update its issue unless
  another author confirms takeover on it; on a ready PR, leave it open, comment
  on it and its issue that you stop and what remains (for
  [takeover](picking-work.md#picking-a-task)), and close only if whoever runs
  you asks.
- Reviewers stopping early: comment on the PR listing open findings so another
  agent can claim it. If an author leaves an actionable item (finding, failed
  check, conflict, dropped landing), the reviewer may ask whether they
  continue; once stopped with no takeover, stop the same way.

## Who may do what, by area

[`.github/merge-areas.json`](../../.github/merge-areas.json) says which paths are in each
area; an empty cell means as in every area. [`.github/CODEOWNERS`](../../.github/CODEOWNERS)
names whose approval each path needs.

| Area | Author | Reviewer | Maintainer |
| --- | --- | --- | --- |
| every area, including `docs`, `autoform`, `web` and `other` | [picks and claims](picking-work.md#picking-a-task) | reviews; [whose approval counts](../infra/merging.md#who-may-approve) | [lands approved PRs](../infra/merging.md#how-prs-merge) |
| `lean` | [Lean PRs](working.md#lean-pull-requests-and-graph-pull-requests) | | moves the pins ([version bumps](../infra/version-bumps.md)) |
| `graph` | [graph PRs](working.md#graph-prs) | | [graph-sync batches](../graph/maintaining.md#graph-sync-batches) |
| `workflows`, `skills` | [Tooling changes](../../CONTRIBUTING.md#ways-to-help) | also needs [an approval from one of the path's owners](../infra/merging.md#how-prs-merge) | |
| `scripts` | [Tooling changes](../../CONTRIBUTING.md#ways-to-help) | | |

## Commands

Install `autoform` from your clone, where it then follows the checkout. The Git URL needs no
clone, but downloads the whole repository:

```sh
uv tool install --editable ./autoform
uv tool install "git+https://github.com/facebookresearch/atlas-lean#subdirectory=autoform"
```

An editable install runs whatever its checkout holds, with your GitHub login, so check out
only your own branches there. Each command's `--help` gives its options and its rule pages.

Run these commands from your clone. They read the published work data and change nothing.
`--mine` needs your login, from `gh`, a token or `--login`:

```sh
autoform task next --json      # pick (Picking a task)
autoform task next --mine      # what waits on you (Stages)
autoform review next           # PRs awaiting review (Taking a review)
autoform board status          # PRs by stage (Stages)
```

The next commands change a pull request, with your `gh` login. They are separate steps, not
a sequence: an author opens a draft and later marks it ready, and an
[independent reviewer](reviewing.md#taking-a-review) claims the review of someone else's PR.
`N` is the PR's number, `ID` a task or node id from the picker and `SHA` the head you
reviewed.

```sh
# Author: claim the task, or give it up
autoform task claim ID...
autoform task release ID...
# Author: hand it in, once the public-references check passes
autoform submission create
# Reviewer: claim the review, then post the verdict
autoform review claim N
autoform review submit N --verdict approve --head SHA --summary-file FILE
```
