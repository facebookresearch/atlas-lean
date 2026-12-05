# Filtered colimits preserve trivial Kan fibrations

An ordinary filtered colimit of a diagram of trivial Kan fibrations of pointed simplicial sets is a trivial Kan fibration. No condition that the structure maps be monomorphisms or cofibrations is imposed.

## Proof sketch

A lifting square against ∂Δ[m]_+→Δ[m]_+ is finite. Factor its two maps through a common stage using finite presentability and pass to a later stage at which the square commutes. Lift there and take its image in the colimit. This proves the right lifting property for every generating boundary inclusion. The same argument with horns proves preservation of Kan fibrations.

## Depends on

- [Pointed simplicial sets](../../../../not-yet-classified/basic/pointed-sset.md)
- [Kan complex](../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/kan-complex.md)

## Proof depends on

- [Finite pointed simplicial sets are finitely presentable](finite-pointed-simplicial-presentability.md)

## Expansion

Formalize the finite lifting square and its common-stage lift.

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Lemma 7.4.1, pp 187–188, finite lifting proof; the arbitrary filtered diagram assertion is derived by the same common-stage argument.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Theorem 3.6.5 and Corollary 3.6.6 for the pointed boundary and horn tests.
