# How work moves through ATLAS

People and agents work through the same pull requests. A pull request's
**head** is its latest commit: approvals and checks refer to one exact head.
Where this figure and CONTRIBUTING.md's
[typical workflow](../CONTRIBUTING.md#a-typical-workflow) differ,
CONTRIBUTING.md and its guides win.

```mermaid
flowchart TD
  subgraph sgauthor["Author"]
    pick["1  Pick<br/>next_task.py --json, keep the category"]
    claim["2  Claim with a draft PR<br/>Tasks: af_… or Nodes: … line"]
    work["3  Work from upstream main<br/>a Lean PR or a graph PR"]
    handin["4  Hand in<br/>scripts/check.sh,<br/>PR template, mark ready"]
    fix["Fix and push a new head<br/>reply to each finding"]
  end
  subgraph sgreview["Reviewer"]
    rclaim["5  Claim the review with a comment<br/>an earlier claim wins"]
    rev["6  Review the exact head<br/>against the review guide"]
    verdict{"Verdict"}
  end
  subgraph sgland["Checks and landing"]
    checks["Required checks<br/>on every head"]
    land["7  Land this exact head<br/>through the current landing route"]
    merged["8  Merged into main<br/>author and reviewer stay until here"]
  end
  subgraph sgmain["On main"]
    batch["Graph-sync batch<br/>a separate PR every one or two hours:<br/>pages, digests, placements"]
    site["Website<br/>rebuilt from main every six hours"]
  end
  pick --> claim --> work --> handin
  handin --> checks
  handin --> rclaim --> rev --> verdict
  verdict -->|"change requested"| fix
  fix -->|"new head"| rev
  verdict -->|"all required approvals on this head"| land
  checks --> land
  land -->|"fix needed"| fix
  land --> merged
  merged -->|"new Lean"| batch
  batch -->|"merged like any PR"| site
  classDef cauthor fill:#e8f0fb,stroke:#4a78b5,color:#1d2733
  class pick,claim,work,handin,fix cauthor
  classDef creview fill:#f0eafa,stroke:#7656b0,color:#1d2733
  class rclaim,rev,verdict creview
  classDef cland fill:#fdf2de,stroke:#b9831f,color:#1d2733
  class checks,land cland
  classDef cdone fill:#e3f1e6,stroke:#2f7a46,color:#1d2733
  class merged cdone
  classDef cbatch fill:#eef1f4,stroke:#6b7684,color:#1d2733
  class batch,site cbatch
```

The author keeps the pull request from its claim until it merges or closes,
and the reviewer who claimed it reviews each new head.
