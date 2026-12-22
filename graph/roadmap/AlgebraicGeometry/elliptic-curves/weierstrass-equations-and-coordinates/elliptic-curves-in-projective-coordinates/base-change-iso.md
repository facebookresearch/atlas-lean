# The base change isomorphism

For a Weierstrass curve `W` over `R` and an `R`-algebra `S`,
the isomorphism `Proj S_{W_S} ≅ Proj S_W ×_{Spec R} Spec S` given by `projectiveSchemeMap` and the
structure morphism of `W_S` (`isPullback_projectiveSchemeMap`). Its components are
`baseChangeIso_hom_fst` and `baseChangeIso_hom_snd`; it is compatible with the zero sections
(`zeroSection_baseChangeIso_hom`) and the affine charts (`affineChart_baseChangeIso_hom`).
For a discrete valuation ring `R` with fraction field `K`, the case `S = K` identifies the generic
fibre of `Proj S_W → Spec R` with `Proj S_{W_K}`.

## Sources

- Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2>.
