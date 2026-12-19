# Detecting a limit in a comma category

Let $L:A\to T$ and $R:B\to T$ be functors. Their comma category has objects $(a,b,u:L(a)\to R(b))$ and projections to $A$ and $B$. For a diagram $F$ in this category, assume $R$ preserves the limit of the projection of $F$ to $B$. A cone on $F$ is limiting if projecting it to $A$ and to $B$ gives limiting cones in both categories.

## Idea

The two projections determine the components of a candidate factorisation. Preservation on the right ensures these components satisfy the square required of a comma morphism.

## Statements

- [The two comma projections detect a limiting cone](the-two-comma-projections-detect-a-limiting-cone.md) — `CategoryTheory.Comma.fstSndJointlyReflectLimit`.

## In Mathlib

- [Limits after restricting the allowed arrows — `CategoryTheory.MorphismProperty.Comma.forgetCreatesLimitOfClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/MorphismProperty.lean#L32 "CategoryTheory.MorphismProperty.Comma.forgetCreatesLimitOfClosed")
