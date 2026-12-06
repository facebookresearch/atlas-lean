# Is Scheme Theoretically Dominant pullback fst fraction Ring

Let `R` be a domain with fraction field `K` and `f : X ⟶ Spec R` a flat morphism. Then the
projection `X ×_{Spec R} Spec K ⟶ X` from the generic fibre is scheme-theoretically dominant: its
kernel ideal sheaf is zero, i.e. its scheme-theoretic image is all of `X`.

This is the density step in the argument of B. Conrad, *Minimal models for elliptic curves*,
Example 2.5, p. 2 ("`R`-flatness forces the `K`-fibers to be dense"), strengthened to
scheme-theoretic density, proved as in Stacks Lemma 31.14.4 (Tag 07ZU)
and Lemma 29.26.15 (Tag 081H); the latter is Mathlib's
`AlgebraicGeometry.IsSchemeTheoreticallyDominant.pullbackFst`. The source states it for `R` a
discrete valuation ring; here `R` is any domain. For a discrete valuation ring the projection is a
quasi-compact open immersion (`isOpenImmersion_and_isSchemeTheoreticallyDominant_pullback_fst`),
for which scheme-theoretic dominance is the scheme-theoretic density of the source.
