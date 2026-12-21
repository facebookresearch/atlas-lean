# The canonical t-structure on the derived category

In the chosen derived category of an abelian category, for an object X and an integer n, the canonical t-structure puts X in degrees at most n when X is isomorphic to the image of an integer-graded cochain complex whose terms above n are zero objects. Its class of degrees at least n is defined by the corresponding condition that the terms below n are zero objects.

## Idea

Adding a two-term contractible complex far above a proposed upper bound need not preserve the bound on terms. It does preserve the derived object, which explains the use of an isomorphic representative.

## Statements

- [The two degree bounds of the canonical t-structure](the-two-degree-bounds-of-the-canonical-t-structu.md) — `DerivedCategory.TStructure.t`.

## In Mathlib

- [If $\mathrm{Ext}$ is $w$-small, shifted morphisms between two complexes, each cohomologically concentrated in a single degree, form a $w$-small type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/TStructure.lean#L41 "CategoryTheory.HasExt.hasSmallLocalizedShiftedHom_of_isLE_of_isGE")
