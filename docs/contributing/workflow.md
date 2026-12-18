# The workflow

How a task becomes merged work, and who owns each step. This page only
orders the steps and links each rule's home; it states no rule of its own.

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

Each box is a step as the
[atlas-solve-issue](../../.agents/skills/atlas-solve-issue/SKILL.md) and
[atlas-review-pr](../../.agents/skills/atlas-review-pr/SKILL.md) skills name
it, which give its procedure; its prefix says who takes it. A stage name under
a box or on an arrow is the [stage](../infra/work-in-progress.md#stages) the
pull request enters there: the usual path, not every case.

| Step | Rules in |
| --- | --- |
| Pick | [Picking a task](picking-work.md#picking-a-task) |
| Claim | [Claim the work you start](picking-work.md#claim-the-work-you-start) |
| Work | [Working on a pull request](working.md), [Code style](code-style.md) |
| Hand it in | [Reviewing](reviewing.md), [Required checks](../infra/github-ci.md#required-checks) |
| Pick and claim | [Claiming a review](../infra/work-in-progress.md#claiming-a-review) |
| Review, Post | [Reviewing](reviewing.md), [Who may approve](../infra/merging.md#who-may-approve) |
| Get it approved | [How PRs merge](../infra/merging.md#how-prs-merge) |
| Land it | [Merge tasks](../infra/merging.md#merge-tasks), [atlas-merge-task](../../.agents/skills/atlas-merge-task/SKILL.md) |

A task that [`claims-public.json.gz`](picking-work.md#claim-the-work-you-start)
lists is taken even without a pull request. Every change still goes through an
ordinary GitHub pull request.

## Who owns the next step

The [stage table](../infra/work-in-progress.md#stages), side stages included,
says whose move each pull request waits on; `--mine` below lists yours, and
people see the same on the
[control board](../infra/work-in-progress.md#the-control-board) once it is
published. Task and review claims lapse as the Claim and Pick and claim rows'
pages say; a pull request its author left is taken over as step 2 of
[Picking a task](picking-work.md#picking-a-task) says.

## Who may do what, by area

The areas are those of `.github/merge-areas.json`
([Merge tasks](../infra/merging.md#merge-tasks)). An empty cell means as in
every area. [`.github/CODEOWNERS`](../../.github/CODEOWNERS) names whose
approval each path needs.

| Area | Author | Reviewer | Merger, who runs a merge task | Maintainer |
| --- | --- | --- | --- | --- |
| every area, including `docs`, `autoform`, `web` and `other` | [picks and claims](picking-work.md#picking-a-task) | reviews; [whose approval counts](../infra/merging.md#who-may-approve) | [queues under its merge task, or lists it for the core maintainers](../../.agents/skills/atlas-merge-task/SKILL.md) | [lands through the maintainers' publishing account](../infra/merging.md#how-prs-merge) |
| `lean` | [Lean pull requests](working.md#lean-pull-requests-and-graph-pull-requests) | | | moves the pins ([version bumps](../infra/version-bumps.md)) |
| `graph` | [graph PRs](working.md#graph-prs) | | | [graph-sync batches](../graph/maintaining.md#graph-sync-batches) |
| `workflows`, `skills` | [Fleet tooling changes](../../CONTRIBUTING.md#ways-to-help) | [protected paths](../infra/merge-checks.md#before-a-pull-request-joins-a-batch) | | |
| `scripts` | [Fleet tooling changes](../../CONTRIBUTING.md#ways-to-help) | | | |

A fleet orchestrator takes no task in any area: see
[atlas-orchestrate-fleet](../../.agents/skills/atlas-orchestrate-fleet/SKILL.md).

## Commands

Run the Python ones from a clean checkout of upstream `main`, and set
`GH_REPO=facebookresearch/atlas-lean` in the environment for `gh`.

These read and change nothing:

```sh
python3 scripts/graph/next_task.py --json      # pick (Picking a task)
python3 scripts/graph/next_task.py --mine      # what waits on you (Stages)
python3 scripts/graph/next_task.py --merge     # merger: area holders, a snapshot from the in-progress list; preflight decides (atlas-merge-task)
```

These write, each to one pull request (`N`): your draft or the one you
review. For the draft, `HEAD_REF` is your pushed topic branch (`LOGIN:BRANCH`
from a fork), `CLAIM_LINE` the
[claim line](picking-work.md#claim-the-work-you-start) for the task, and
`TITLE` the pull request title.

```sh
gh pr create --draft --base main --head "$HEAD_REF" --title "$TITLE" --body "$CLAIM_LINE"   # claim (Claim the work you start)
gh pr ready N                                  # hand it in (Reviewing)
gh pr comment N --body "Review claim"          # claim a review (Claiming a review)
```
