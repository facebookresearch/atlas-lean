# Is Open Immersion and is Scheme Theoretically Dominant pullback fst

Let `R` be a discrete valuation ring with fraction field `K` and `f : X ⟶ Spec R` a flat
morphism. Then the projection `X ×_{Spec R} Spec K ⟶ X` from the generic fibre is an open
immersion which is scheme-theoretically dominant: the generic fibre is a scheme-theoretically
dense open subscheme of `X`. (It is then dominant, and injective on sections over every open, by
Mathlib's instance for quasi-compact morphisms and `Scheme.Hom.app_injective`.)

This is the density step in the argument of B. Conrad, *Minimal models for elliptic curves*,
Example 2.5, p. 2, strengthened to scheme-theoretic density, with the proof of Stacks
Lemma 31.14.4 (Tag 07ZU) and Lemma 29.26.15 (Tag 081H). Scheme-theoretic density is expressed by
Mathlib's `IsSchemeTheoreticallyDominant` (zero kernel ideal sheaf).
