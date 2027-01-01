# Picking work

Use the picker to find a statement to write, a proof to complete, a broad graph page to
break down or a pull request (PR) to review. The picker suggests work but reserves
nothing: once you have chosen, [claim it](#claim-the-work-you-start) so that nobody else
starts the same task.

## Picking a task

From the repository root, run the picker ([install `autoform`](workflow.md#commands) first):

```sh
autoform task next --json
```

It leaves out tasks already taken and offers work in this order:

1. **What waits on you (handle first):** with your login (token or `--login`),
   change requests, failed checks or conflicts on your PRs, or new heads on PRs
   you review (`--mine` shows only these).
2. **Takeovers:** with your login, [`takeover`](../infra/work-in-progress.md#what-it-holds)
   PRs, longest silent first, but never one you opened or reviewed. (Lapsed drafts release
   their claims and are not takeovers.) To take one over:
   - Verify that the author has not resumed (leave it if they have, unless explicitly
     handed over) and that neither you nor whoever runs you reviewed it or wrote any of
     its commits.
   - Announce the takeover on it.
   - Open your own PR carrying its work, its `Tasks:` or `Nodes:` line, a link to it and
     its open review findings. Never push to its branch. The earliest qualifying
     replacement counts, not the first comment.
3. **Reviews:** with verified upstream write access, review when the median
   `awaiting-review` age exceeds 24 hours or there are more awaiting review
   than drafts in work (`allocation.review_backlog`); otherwise take new work.
   The picker offers eligible PRs oldest first. `autoform review next` lists the PRs
   awaiting review that you did not open: candidates only, as `autoform review claim`
   checks your independence before it claims. Follow
   [Taking a review](reviewing.md#taking-a-review).
4. **New work:** free tasks ranked by [area weight](#which-areas-come-first), statements
   before proofs, aiming for one graph task in four across all claims. The picker draws
   randomly among the first-ranked free tasks, one area at a time. Keep the kind of task
   it gives you.

**Check that a new task is still free, then [claim it](#claim-the-work-you-start).** With a
token, the picker live-checks its first candidate, and `autoform task claim` checks a task
again, live, before it claims it. To claim by hand, check GitHub yourself unless the picker
confirmed that exact task free, and whenever it warns on [freshness](#freshness). A task
can be claimed without a PR.

Take only picker-offered or maintainer-assigned work (issue or direct request);
never invent tasks, and stop and tell whoever runs you if none are offered.

- `--kind` (e.g. `--kind graph`) is only for assigned work, and skips takeovers and
  reviews. `--domain` (node id or prefix, e.g. `Biology`) restricts new work and takeovers.
- The picker is read-only, unless you pass `--claim` to claim the first new task it offers.
  It offers no reviews without a token, and sends tokens only to the GitHub API.

## Claim the work you start

For a [graph task](#graph-tasks), read the node's page and annotation before you claim it.

`autoform task claim ID...` checks that each task is free, then takes the first two steps
below for you: it scans a new branch of upstream `main`, pushes it to `--remote` (the remote
of your fork, by default `origin`) and opens the draft from the PR template.

- **Branch, then scan before you push:** [start](working.md#size-and-branches) from
  current upstream `main`, and run the [public-references check](working.md#public-references)
  before your branch's first push and every push after.
- **Open a draft PR** with a `Tasks: af_…` (formalization) or `Nodes: …` (graph
  `claim_target`) line in its description. Nothing else in a PR claims a task: not its
  title, branch name, prose or an HTML comment.
- **For an issue,** read it, its comments and its linked PRs, and link your PR from the
  issue when you open it. Issue numbers don't go on the claim line.
- **Earliest claim wins:** the first qualifying draft PR holds a free task, and a later
  draft claiming the same task picks again.
- **Tasks in `claims-public.json.gz` are taken.** Its `claimed_ids` maps each task id to
  `by` (`pr#N` or `internal`) and `state` (`in_work` or `in_review`).
- **Held claims:** if whoever runs you holds the task without a PR, skip the
  draft; push your branch as you go, after the same check, and open one
  ready-for-review PR with its `Tasks:`/`Nodes:` line. Assignment alone is not
  a claim.
- **Lapse:** drafts without a push for 7 days lose their claims.
- **Release:** `autoform task release ID...` takes a task off your PR's claim line, and
  closes a draft left claiming nothing. A ready PR is never closed: releasing its last
  task is refused, and the claim stays.
- **Outsider cap:** authors not in `.github/CODEOWNERS` claim at most 5 tasks
  and nodes per PR (first listed).
- **Legacy claims:** pre-cutover PRs, which claimed by naming declarations in their title,
  body or branch, keep those claims until closed.
- Claims reserve nothing else: anyone may review, fix or improve merged code.

Once the work is yours, follow [Working on a pull request](working.md) from draft to
review.

## Graph tasks

A graph task asks you to break a broad planned page down into smaller pages.
Its rows are `phase: graph` (`claim_target` = node id), the
[nodes still to expand](../graph/pages.md#nodes-still-to-expand). Before
claiming, read the node's page (`## Expansion` first) and annotation, then
follow [Expanding a node](../graph/pages.md#expanding-a-node). Never skip one
as non-Lean work or turn it into a Lean task.

## Which areas come first

[`graph/priorities.json`](../../graph/priorities.json) weighs `graph/roadmap/`
folders so ATLAS complements
[Tau Ceti](https://github.com/TauCetiProject/TauCetiRoadmap): `2` (ATLAS
first), `1` (usual), `0.5` (Tau Ceti roadmaps cover it). The deepest match wins
and `default` covers the rest: `GraphTheory` weighs `2`, but
`GraphTheory/random-graphs` overrides it with `1`. Among the free tasks of the
kind being picked, a higher weight ranks a task earlier, not proportionally
more often. Change weights by PR.

## The job list

**Ready doesn't mean free.** The job list, `tasks.json.gz`, holds the tasks that are ready
to start. Someone may already have taken one, even if nobody has opened a PR for it. So
for new work the picker reads three snapshots by default:

- The [`work-data` release][work-data] supplies `tasks.json.gz` (ready tasks)
  and `in-progress.json.gz` ([PRs in progress](../infra/work-in-progress.md)
  and recent merges).
- The [`public-claims` branch][public-claims] supplies `claims-public.json.gz`.
  It lists claimed tasks, including those held without a PR.

```mermaid
flowchart TD
  release["work-data release"] --> jobs["tasks.json.gz"]
  release --> prs["in-progress.json.gz"]
  branch["public-claims branch"] --> claims["claims-public.json.gz"]
  jobs -->|ready tasks| picker["Picker"]
  prs -->|skip taken or merged tasks| picker
  claims -->|skip claimed tasks| picker
  picker -->|suggests a task| author["Author"]
  author -->|checks it is still free| draft["Draft PR naming the task"]
```

`autoform task list` and `autoform task nodes` report what's ready in your
checkout. They don't check claims.

`tasks.json.gz` records `main`'s `commit` and `commit_date`, `built_at`, and
two lists from that same commit: `tasks` (`autoform task list`: article id,
node, statement or proof phase, Lean declarations, area) and `nodes`
(`autoform task nodes`: node id, area). In both lists the area is the node id
without its last part. Readiness depends on the Lean build.
[`ci.yml`](../../.github/workflows/ci.yml) normally produces the lists on a
push when the previous list's commit is old enough and an input changed.
[`work-data.yml`](../../.github/workflows/work-data.yml) packages the lists
from a successful `main` push. A manual run can produce them without
publishing. Completed tasks leave at the first publication after merge.

[work-data]: https://github.com/facebookresearch/atlas-lean/releases/tag/work-data
[public-claims]: https://github.com/facebookresearch/atlas-lean/tree/public-claims

## Freshness

The picker prints the ages of the job list and the in-progress list. It warns
if the latter is over an hour old or mid-pass (`cursor` set). Past six hours
it still lists work waiting on you and eligible reviews, but refuses takeovers
and new work unless you pass `--allow-stale`.

The [picker](../../autoform/autoform_cli/picker.py) reads `claims-public.json.gz`
from `--claims` if set, otherwise from a non-default `--data`, otherwise from
[`public-claims`][public-claims]. It warns if the file is over an hour old.
If it can't read the file, it warns and continues without it. A PR search
alone can't rule out a claim made without a PR.
