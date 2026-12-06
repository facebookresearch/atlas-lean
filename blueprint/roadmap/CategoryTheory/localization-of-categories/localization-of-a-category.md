# Localization of an ordinary category

For a category C and a specified class W of morphisms, a localization is a functor L:C→D inverting W whose induced functor $W^{-1}C→D$ is an equivalence. The native Mathlib predicate is Functor.IsLocalization. A chosen same-object construction $W^{-1}C$ adjoins formal inverses of W and imposes the functoriality and inverse relations; other localization models agree up to equivalence.

## Sources

- Mathlib, CategoryTheory.Functor.IsLocalization at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Predicate.lean), class IsLocalization, lines 46–54; q_isLocalization, lines 56–64.
- Daniel Quillen, Rational Homotopy Theory, Annals of Mathematics 90 (1969), 205–295 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/quillen-rational.pdf), Part I, §2, localization conventions, pp. 212–214.
