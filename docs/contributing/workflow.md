# The workflow

How a task becomes merged work. This page only orders the steps; each step's
rules are on the page it links.

```mermaid
flowchart TD
  pick["Author: Pick"] --> claim["Author: Claim<br/>in-work"] --> work["Author: Work"] --> handin["Author: Hand it in<br/>awaiting-review"]
  handin --> rclaim["Reviewer: Pick and claim<br/>ongoing-review"] --> review["Reviewer: Review"] --> post{"Reviewer: Post"}
  post -->|"change requested<br/>awaiting-author"| fix["Author: Get it approved"]
  fix -->|"reply or new head"| review
  post -->|"approval that counts, a guard run<br/>ready-to-merge"| land["Maintainers: Land it<br/>merging"]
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
| Get it approved, Land it | [How PRs merge](../infra/merging.md#how-prs-merge) |
