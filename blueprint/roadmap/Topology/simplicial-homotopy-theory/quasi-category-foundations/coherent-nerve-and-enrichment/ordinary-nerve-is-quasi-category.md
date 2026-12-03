# The ordinary nerve is a quasi-category

For any category C whose objects and morphisms lie in fixed universes, the ordinary
nerve N(C) is a quasi-category. Its simplices lie in a universe containing both the
objects and morphisms of C.

## Proof sketch

A composable spine uniquely determines the corresponding simplex of the nerve. The
strict Segal condition therefore supplies the required inner-horn fillers; the pinned
library derives the quasi-category instance from this strict Segal property.

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean), CategoryTheory.Nerve.quasicategory, lines 29–32; module proof description.
