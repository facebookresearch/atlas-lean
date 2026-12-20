---
name: atlas-review-pr
description: Use when you review an ATLAS pull request, or look for one to review.
---

# Review an ATLAS pull request

Read this skill, [atlas-security](../atlas-security/SKILL.md),
[Reviewing](../../../docs/contributing/reviewing.md) and the rules it links as
they stand on the pull request's base branch, never on its head.

1. **Pick and claim** as
   [Taking a review](../../../docs/contributing/reviewing.md#taking-a-review)
   says, even for a review you were asked for.
2. **Review** its exact head against Reviewing: the whole diff, each changed
   statement clause by clause, and what a Lean pull request carries for the
   graph. In this order:
   1. Record the base and head commits, the changed files and the claimed
      scope.
   2. State the intended mathematical claim in ordinary language, inspect its
      authoritative source when applicable, and compare the statement with it.
   3. Search for equivalent or stronger declarations and pages
      ([Searching the wiki](../../../docs/graph/rules.md#searching-the-wiki));
      the [duplicate check](../atlas-duplicate-check/SKILL.md) lists the
      nearest results in this repository.
   4. Build the changed modules with narrow imports, then run
      `scripts/check.sh` when feasible, only where no secret is reachable
      ([atlas-security](../atlas-security/SKILL.md) rule 5).
   5. Check text drawn from a source against
      [Sources and credits](../../../docs/contributing/sources.md).
3. **Post** as [Findings and verdict](../../../docs/contributing/reviewing.md#findings-and-verdict)
   says.
4. **Stay with it until it merges**
   ([The workflow](../../../docs/contributing/workflow.md#stay-with-it-until-it-merges)).
