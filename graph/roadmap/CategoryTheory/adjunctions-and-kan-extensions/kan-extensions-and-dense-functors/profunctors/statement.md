# Profunctors

In Mathlib’s convention a profunctor from C to D with values in universe w is a functor from C to the functor category Dᵒᵖ → Type w: its values are types P(c,d), covariant in c and contravariant in d, and the two actions commute and respect composition and identities.

Source: Mathlib, [`CategoryTheory.Profunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Profunctor/Basic.lean#L52 "CategoryTheory.Profunctor").
