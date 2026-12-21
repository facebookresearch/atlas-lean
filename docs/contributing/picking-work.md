# Picking work

CI publishes two assets on the rolling `work-data` release
(`https://github.com/facebookresearch/atlas-lean/releases/download/work-data/<file>`):
`tasks.json.gz` ([the job list](#the-job-list)) and `in-progress.json.gz`
([work in progress](../infra/work-in-progress.md)).
[`claims-public.json.gz`](https://raw.githubusercontent.com/facebookresearch/atlas-lean/public-claims/claims-public.json.gz)
(branch `public-claims`, refreshed about every 15 minutes) lists tasks held
without a PR yet. Pickers read these snapshots instead of listing PRs/issues
(avoiding GitHub rate limits) and live-check only the chosen task with one
search; the earliest-claim rule settles rare search lag.

```mermaid
flowchart LR
  build["Build of main"] --> tasks["tasks.json.gz<br/>the job list"] --> picker["Picker"]
  prs["Open pull requests"] --> wip["in-progress.json.gz<br/>the work under way"] --> picker
  picker -->|"a task"| author["Author"] -->|"opens"| draft["Draft pull request<br/>the claim"]
  draft -.-> prs
```

## Picking a task

`python3 scripts/graph/next_task.py --json` offers, in order (details in
`next_task.py`'s docstring):

1. **What waits on you (handle first):** with your login (token or `--login`),
   change requests, failed checks or conflicts on your PRs, or new heads on PRs
   you review (`--mine` shows only these).
2. **Takeovers:** [`takeover`](../infra/work-in-progress.md#what-it-holds) PRs,
   longest silent first (with login; never one you opened or reviewed; lapsed
   drafts release claims and are not takeovers). Before taking over, verify the
   author has not resumed (leave it if they have unless explicitly handed over)
   and neither you nor whoever runs you reviewed it or wrote any of its commits.
   Announce the takeover on it. Open your own PR carrying its work,
   its `Tasks:` or `Nodes:` line, a link to it and its open review findings;
   never push to its branch. The earliest qualifying replacement counts, not
   the first comment.
3. **Reviews:** with verified upstream write access, review when the median
   `awaiting-review` age exceeds 24 hours or there are more awaiting review
   than drafts in work (`allocation.review_backlog`); otherwise take new work.
   The picker offers eligible PRs oldest first. Follow
   [Taking a review](reviewing.md#taking-a-review).
4. **New work:** rank free tasks by [area weight](#which-areas-come-first),
   statements before proofs, targeting one graph task in four across all
   claims. The picker draws randomly among the first-ranked free tasks, one
   area at a time. Keep the kind given.
   `--type` (e.g. `--type graph`) is only for assigned work and skips takeovers
   and reviews; `--domain` (node id or prefix, e.g. `Biology`) restricts new
   work and takeovers.
5. **Live check, then claim:** with a token, the picker live-checks its first
   candidate; check GitHub yourself unless it confirmed that exact task free,
   and whenever it warns on [freshness](#freshness).

Take only picker-offered or maintainer-assigned work (issue or direct request);
never invent tasks, and stop and tell whoever runs you if none are offered. The
picker is read-only, offers no reviews without a token, sends tokens only to
the GitHub API, and never offers [merge tasks](../infra/merging.md#merge-tasks)
(maintainer-assigned).

## Claim the work you start

- **Open a draft PR** with a `Tasks: af_…` (formalization) or
  `Nodes: …` (graph `claim_target`) line in its description. Nothing else in
  a PR claims a task: not its title, branch name, prose or an HTML
  comment. For an issue, read it, its comments and linked PRs;
  link yours from the issue when you open it.
- **Earliest claim wins:** a later draft claiming the same task picks again.
- **Tasks in `claims-public.json.gz` are taken** (`claimed_ids` maps id to
  `by`—`pr#N` or `internal`—and `state`—`in_work` or `in_review`).
- **Held claims:** if whoever runs you holds the task without a PR, skip the
  draft; push your branch as you go and open one ready-for-review PR with its
  `Tasks:`/`Nodes:` line. Assignment alone is not a claim.
- **Lapse:** drafts without a push for 7 days lose their claims.
- **Outsider cap:** authors not in `.github/CODEOWNERS` claim at most 5 tasks
  and nodes per PR (first listed).
- Pre-cutover PRs keep legacy claims (declarations in title, body or branch)
  until closed.
- Claims reserve nothing else: anyone may review, fix or improve merged code.

## Graph tasks

`phase: graph` rows (`claim_target` = node id) are
[nodes still to expand](../graph/rules.md#nodes-still-to-expand). Before
claiming, read the node's page (`## Expansion` first) and annotation, then
follow [Expanding a node](../graph/rules.md#expanding-a-node). Never skip one
as non-Lean work or turn it into a Lean task.

## Which areas come first

[`graph/priorities.json`](../../graph/priorities.json) weighs `graph/roadmap/`
folders (deepest match wins; `default` covers the rest) so ATLAS complements
[Tau Ceti](https://github.com/TauCetiProject/TauCetiRoadmap): `2` (ATLAS
first), `1` (usual), `0.5` (Tau Ceti roadmaps cover it). Change weights by PR.

## The job list

`tasks.json.gz` records `main`'s `commit` and `commit_date`, `built_at`, and
two lists from that same commit: `tasks` (`autoform work list`: article id,
node, statement or proof phase, Lean declarations, area) and `nodes`
(`autoform work nodes`: node id, area). In both lists the area is the node id
without its last part. Readiness depends on the Lean build.
[`ci.yml`](../../.github/workflows/ci.yml) normally produces the lists on a
push when the previous list's commit is old enough and an input changed.
[`work-data.yml`](../../.github/workflows/work-data.yml) packages the lists
from a successful `main` push. A manual run can produce them without
publishing. Completed tasks leave at the first publication after merge.

## Freshness

The picker prints both lists' ages. It warns when the in-progress list is over
an hour old or mid-pass (`cursor` set). Past six hours it still lists work waiting
on you and eligible reviews, but refuses takeovers and new work unless `--allow-stale`.
It reads `claims-public.json.gz` from `--claims` if set, otherwise from a
non-default `--data`, otherwise from the `public-claims` branch. See the
[picker docstring](../../scripts/graph/next_task.py) for retries and warnings.
Merged tasks stay in the job list until its next publication, held meanwhile
by `in-progress.json.gz`.
