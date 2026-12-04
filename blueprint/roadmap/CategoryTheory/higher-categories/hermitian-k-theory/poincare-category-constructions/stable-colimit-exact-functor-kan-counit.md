# The Kan counit for exact functors from a stable colimit

Suppose C_infinity=colim_{k∈K}C_k in Cat_ex, with maps i_k, and f:C_infinity→D is exact with D cocomplete stable. Then the canonical counit colim_k (i_k)_!(i_k)^*f→f is an equivalence of exact functors.

## Proof sketch

Exact restriction gives an equivalence Fun_ex(C_infinity,D)≃lim_k Fun_ex(C_k,D), by the colimit universal property in the closed stable-category setting. Its left adjoint is computed by the displayed Kan-extension colimit. The counit of this adjunction is therefore invertible.

## Depends on

- [Limits and colimits of small stable categories](small-stable-category-limits-colimits.md)
- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Generic stable infinity-category / exact-functor and chosen spectrum model comparison.
2. U-small limits/colimits of Cat_ex(U), finite-colimit category and stable reflection.
3. Bicartesian-fibration total (co)limits and full exact-functor/Kan adjunction.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Lemma 6.1.5 with proof, p. 117.
