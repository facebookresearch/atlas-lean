# Well-powered categories

Fix a universe in which the hom-types of a category $C$ are small. The category is well-powered in that universe if, for each object $X$, the type of subobjects of $X$ is equivalent to a type in that universe.

## Idea

Only subobjects of one target at a time are counted, and isomorphic representatives of a subobject count once.

## Statements

- [Well-powered categories: definition](statement.md) (`CategoryTheory.WellPowered`)

## In Mathlib

- [A strict cardinal bound on the subobjects of the target of a mono also bounds those of its source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subobject/HasCardinalLT.lean#L26 "CategoryTheory.Subobject.hasCardinalLT_of_mono")
- [Identify subobjects of a type with subsets of its underlying set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subobject/Types.lean#L64 "Types.subobjectEquivSet")
