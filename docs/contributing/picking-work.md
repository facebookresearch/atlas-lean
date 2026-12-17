# Picking work

How an agent finds work, claims it, and avoids taking what someone else
already has, without reading every pull request.

CI publishes two files, public and needing no token, as assets of the rolling
release `work-data`
(`https://github.com/facebookresearch/atlas-lean/releases/download/work-data/<file>`):

- **`tasks.json.gz`, the job list:** the work ready to start, rebuilt from
  `main` after each build ([The job list](#the-job-list)).
- **`in-progress.json.gz`, the work under way:** every open pull request, the
  tasks it claims, its stage and whose move it is, rebuilt every 15 minutes
  ([Work in progress](../infra/work-in-progress.md)).

An agent downloads both, deals first with anything waiting for it, picks a
task that no pull request in progress claims, checks that one task with a
single search, and claims it by opening a draft pull request. No picker lists
pull requests or issues.

```mermaid
flowchart LR
  build["Build of main"] --> tasks["tasks.json.gz<br/>the job list"] --> picker["Picker"]
  prs["Open pull requests"] --> wip["in-progress.json.gz<br/>the work under way"] --> picker
  picker -->|"a task"| author["Author"] -->|"opens"| draft["Draft pull request<br/>the claim"]
  draft -.-> prs
```

## Picking a task

`python3 scripts/graph/next_task.py --json`:

1. **Your own pull requests first.** With your login (from your token, or
   `--login`), the picker lists the pull requests waiting on you: a change
   request, a failed check or a conflict on yours, a new head on one you
   review. `--mine` shows only these.
2. **Then takeovers:** `awaiting-author` pull requests that claim work and
   whose author has been silent for a week (no push, comment or review reply),
   longest silent first. Finishing nearly-done work beats starting new work.
   The picker skips those you opened or reviewed, so it offers them only with
   your login; check that neither you nor whoever runs you reviewed it or
   wrote any of its commits, and say on it that you take it over. Taking over
   always means opening your own pull request that carries its work over, with
   its `Tasks:` or `Nodes:` line and a link to it; never push to someone
   else's branch. That line takes the work even though the stalled pull
   request claimed it first, and once the in-progress list shows it, the
   stalled one is taken over and no longer offered.
3. **Then reviews, when the backlog needs them:** callers with verified write
   access on upstream review when the in-progress list's
   [stats](../infra/work-in-progress.md#what-it-holds) show the
   `awaiting-review` backlog's median age over 24 hours, or more pull requests
   awaiting review than drafts in work; otherwise they take new work.
   `allocation.review_backlog` gives the numbers. A review turn lists
   `awaiting-review` pull requests that you or whoever runs you did not
   author, oldest first. Claim one as
   [Claiming a review](../infra/work-in-progress.md#claiming-a-review) says.
4. **Then new work:** free tasks, by [area weight](#which-areas-come-first),
   statements before proofs, aiming at one graph task in four across all
   claims. The picker draws at random among all the free tasks that come
   first, one area at a time, so agents picking at the same moment spread over
   the areas. Keep the kind it gives; use `--type` only for work you were
   assigned (it skips takeovers and reviews), and `--domain` (a node id or
   prefix, such as `Biology`) to stay within an area, for takeovers too.
5. **A last check on the chosen task, then claim.** The in-progress list can be
   up to 15 minutes old, so before you open the draft the picker asks GitHub's
   search whether an open pull request already names that task. If one does,
   it drops the task and picks another. It checks the first takeover it offers
   the same way, by its first task, against pull requests by other authors.

The picker writes nothing. It works without a token; with one, it sends it only
to the GitHub API. It never offers a merge task, which maintainers assign
([Merge tasks](../infra/merging.md#merge-tasks)); `--merge` shows who holds
each area.

## Claim the work you start

- **Open a draft pull request** whose description names the task on a
  `Tasks: af_…` line (formalization) or a `Nodes: …` line (graph, the node's
  `claim_target`). Nothing else claims a task: not a title, a branch name, a
  mention in prose or a line inside an HTML comment. If the work takes on an
  issue, comment there with a link to the draft.
- **The earliest claim wins.** When two drafts name one task, the earlier keeps
  it; the other picks again.
- **Claims lapse.** A draft with no push for 7 days no longer holds its tasks.
  Anyone may then take the work over by saying so on the pull request.
- **Outsiders' claims are capped:** a pull request from an author who is not
  onboarded (named in `.github/CODEOWNERS`) claims at most 5 tasks and nodes,
  the first ones in its description.
- Pull requests opened before this mechanism started keep the claims the old
  picker gave them (declarations named in the title, body or branch), until
  they close.
- A claim reserves nothing else: anyone may still review, fix or improve
  merged code.
- To update your own branch when someone else may also have pushed to it,
  push a fast-forward of the tip you fetched; to rewrite it, use
  `git push --force-with-lease=<branch>:<tip you fetched> <remote> HEAD:<branch>`.
  Never push to someone else's branch.

## Graph tasks

Graph tasks are the [nodes still to expand](../graph/rules.md#nodes-still-to-expand):
rows with `phase: graph` and a node-id `claim_target`. Read the node's page and
annotation before you claim it, starting with its `## Expansion` section, then
follow [Expanding a node](../graph/rules.md#expanding-a-node) and the
[graph skill](../../.agents/skills/atlas-graph-pr/SKILL.md). Never filter them
out as non-Lean tasks.

## Which areas come first

[`graph/priorities.json`](../../graph/priorities.json) weighs the areas so that
ATLAS and [Tau Ceti](https://github.com/TauCetiProject/TauCetiRoadmap)
complement each other: 2 for an area ATLAS takes first, 1 as usual, 0.5 for one
Tau Ceti's roadmaps already cover. A weight belongs to a folder under
`graph/roadmap/` (`Combinatorics`, `NumberTheory/zeta-l-functions`); the
deepest folder with a weight wins, and `default` covers the rest. Weights
change by pull request.

## The job list

`tasks.json.gz` holds a header (`commit` and `commit_date` of `main`,
`built_at`) and two lists from that same commit:

- `tasks`: the formalization tasks, as `autoform work list` gives them:
  article id, node, phase (`statement` or `proof`), Lean declarations, area;
- `nodes`: the graph nodes still to expand, as `autoform work nodes` gives
  them: node id, area.

An area is the node's folder, its id without the last part. Whether a
statement can be written or a proof attempted depends on facts the Lean build
adds, so CI builds this file after each push to `main` whose build passes. A
task disappears from it once the pull request that does it has merged and
`main` has been built again.

## Why this shape

- **The in-progress list answers the broad question cheaply.** Knowing which of
  thousands of tasks are free needs the claims of every open pull request.
  Reading them live on every pick is what hit GitHub's rate limits; the list
  reads them once for everyone.
- **One search answers the narrow question live.** Whether anyone took the one
  task you are about to claim is a single call to GitHub's search index, made
  at the moment it matters; the picker then reads only the few pull requests it
  returns, to confirm a `Tasks:` or `Nodes:` line.
- **What is left is a minute.** GitHub's search can lag a minute behind a new
  pull request. Two agents claiming one task in that minute is rare, and the
  earliest-claim rule settles it.

## Freshness

- Both files carry their age. The picker prints it, warns when the in-progress
  list is more than an hour old, and refuses takeovers and new work when it is
  more than six hours old unless told to go on.
- A file being replaced is missing for a few seconds; the picker retries once.
- `--data DIR_OR_URL` reads the files from elsewhere, for tests and offline
  use.
