# Detecting a limit in a comma category

Let L:A → T and R:B → T be functors. For a diagram F in their comma category, assume R preserves the limit of the projection of F to B. A cone on F is limiting if its projections to both A and B are limiting.

## Idea

The two projections determine the components of a candidate factorisation. Preservation on the right ensures these components satisfy the square required of a comma morphism.

## Statements

- [The two comma projections detect a limiting cone](the-two-comma-projections-detect-a-limiting-cone.md) — `CategoryTheory.Comma.fstSndJointlyReflectLimit`.

## In Mathlib

- [Limits after restricting the allowed arrows — `CategoryTheory.MorphismProperty.Comma.forgetCreatesLimitOfClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/MorphismProperty.lean#L32 "CategoryTheory.MorphismProperty.Comma.forgetCreatesLimitOfClosed")
