# The Kan counit for exact functors from a stable colimit

Suppose $C_{infinity}$=$colim_{k∈K}$$C_{k}$ in $Cat_{\mathrm{ex}}$, with maps $i_{k}$, and f:$C_{infinity}$→D is exact with D cocomplete stable. Then the canonical counit $colim_{k}$ ($i_{k}$)_!($i_{k}$)^*f→f is an equivalence of exact functors.

## Proof sketch

Exact restriction gives an equivalence $Fun_{\mathrm{ex}}$($C_{infinity}$,D)≃$lim_{k}$ $Fun_{\mathrm{ex}}$($C_{k}$,D), by the colimit universal property in the closed stable-category setting. Its left adjoint is computed by the displayed Kan-extension colimit. The counit of this adjunction is therefore invertible.

## Depends on

- [Limits and colimits of small stable categories](small-stable-category-limits-colimits.md)
- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Use the colimit universal property to identify the full restriction functor on exact functors and their transformations.
2. Construct its left adjoint by Kan extensions.
3. Identify the counit at each diagram stage.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Lemma 6.1.5 with proof, p. 117.
