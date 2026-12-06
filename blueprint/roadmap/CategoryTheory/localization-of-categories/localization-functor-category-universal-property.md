# The functor-category property of ordinary localization

For a localization L:C→D at W and any category E, precomposition identifies Fun(D,E) with the full subcategory of Fun(C,E) consisting of functors inverting W. In particular it gives bijections on natural transformations between two functors D→E.

## Proof sketch

For the same-object localization, naturality for an inverted arrow follows from naturality for the original arrow by multiplying by its inverse, and hence holds for all composites. The universal construction supplies the unique lift of a W-inverting functor. Transport along the equivalence of localization models gives the general assertion.

## Informally uses

- [Localization of an ordinary category](localization-of-a-category.md)

## Sources

- Mathlib, CategoryTheory.Localization at pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Predicate.lean), functorEquivalence, lines 234–235; fullyFaithfulWhiskeringLeft, lines 266–281.
- Daniel Quillen, Rational Homotopy Theory, Annals of Mathematics 90 (1969), 205–295 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/quillen-rational.pdf), Proposition I.2.2 and proof, pp. 213–214.
