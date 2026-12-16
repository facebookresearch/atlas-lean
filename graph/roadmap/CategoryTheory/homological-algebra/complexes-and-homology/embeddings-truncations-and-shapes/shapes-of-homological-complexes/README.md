# Shapes of homological complexes

A complex shape on an index type is a binary relation specifying the allowed directions of differentials. Each index has at most one successor in the relation and at most one predecessor. Neither is required to exist.

## Idea

On the natural numbers the downward chain shape has no successor for degree zero. This allows a complex to have an endpoint without a special object outside the indexing type.

## Statements

- [Shapes of homological complexes — definition](statement.md) (`ComplexShape`)

## In Mathlib

- [Exclude a differential from an index to itself (`ComplexShape.HasNoLoop`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HasNoLoop.lean#L26 "ComplexShape.HasNoLoop")
