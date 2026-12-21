# Colimits in a slice from underlying colimits

Fix an object $X$ of a category $C$. The slice $C/X$ has arrows to $X$ as objects and commuting triangles over $X$ as morphisms. For any diagram $F$ in $C/X$, if the diagram obtained by forgetting the arrows to $X$ has a colimit in $C$, then $F$ has a colimit in $C/X$.

## Idea

Maps from a diagram over X to X form a cocone. The universal property therefore puts a structure map to X on the colimit of the underlying diagram.

## Statements

- [Existence of a colimit over a fixed object](existence-of-a-colimit-over-a-fixed-object.md) — `CategoryTheory.Over.hasColimit_of_hasColimit_comp_forget`.

## In Mathlib

- [Cofiltered limits and the forgetful functor out of a slice](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Over.lean#L25 "CategoryTheory.Limits.instPreservesCofilteredLimitsOfSizeOverForget")
- [Preservation under postcomposition in slice categories — `CategoryTheory.Limits.PreservesLimitsOfShape.overPost`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Over.lean#L42 "CategoryTheory.Limits.PreservesLimitsOfShape.overPost")
