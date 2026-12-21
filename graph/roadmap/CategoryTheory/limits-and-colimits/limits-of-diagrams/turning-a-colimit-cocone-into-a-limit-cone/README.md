# Turning a colimit cocone into a limit cone

Let F be a diagram from J into the opposite of C. If a cocone on F is colimiting, reversing its legs gives a limiting cone in C on the diagram from the opposite of J obtained by reversing F.

## Idea

The coproduct injections into a sum in the opposite category become product projections in the original category. A map specified by its restrictions to the summands becomes one specified by its coordinates.

## Statements

- [The opposite of a colimit cocone](the-opposite-of-a-colimit-cocone.md) — `CategoryTheory.Limits.isLimitConeLeftOpOfCocone`.

## In Mathlib

- [Cofiltered limits in an opposite category — `CategoryTheory.Limits.has_cofiltered_limits_op_of_has_filtered_colimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Opposites/Filtered.lean#L34 "CategoryTheory.Limits.has_cofiltered_limits_op_of_has_filtered_colimits")
