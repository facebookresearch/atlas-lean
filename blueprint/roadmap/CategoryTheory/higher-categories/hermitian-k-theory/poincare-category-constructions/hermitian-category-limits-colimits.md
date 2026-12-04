# Limits and colimits of hermitian categories

Cat_h admits all small limits and colimits, preserved by Cat_h→Cat_ex. If C_infinity is the underlying limit and r_k:C_infinity→C_k are its maps, the limit structure is lim_k r_k^*Q_k. If C_infinity is the underlying colimit and i_k:C_k→C_infinity its maps, the colimit structure is colim_k (i_k)_!Q_k. Both functor limits and colimits are computed pointwise.

## Proof sketch

The hermitian Grothendieck construction is bicartesian: exact restriction has exact left Kan extension as its left adjoint. Its fibres admit all limits and colimits and its transport functors preserve the corresponding constructions. The standard bicartesian-fibration computation gives the displayed formulas over the underlying stable-category limits and colimits.

## Depends on

- [Hermitian infinity-categories](../duality-and-forms/hermitian-infinity-category.md)
- [Exact Kan extension of quadratic and bilinear structures](../stable-completions/quadratic-left-kan-extension.md)
- [Limits and colimits of small stable categories](small-stable-category-limits-colimits.md)
- [Cartesian fibrations classify contravariant category-valued diagrams](../../infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cartesian-fibration-classification.md)

## Proof depends on

- [Limits and colimits of quadratic functors](../quadratic-structures/quadratic-functor-category-stability.md)
- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Unstraightening commutes with base change](../../infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/unstraightening-base-change.md)

## Expansion

1. Generic stable infinity-category / exact-functor and chosen spectrum model comparison.
2. Cat_ex, opposite action and cartesian Grothendieck construction / right-fibration naturality and core.
3. Pro-extension left adjoint, Kan-via-adjoint restriction, cofinal projections and Omega-infinity filtered continuity.
4. U-small limits/colimits of Cat_ex(U), finite-colimit category and stable reflection.
5. Bicartesian-fibration total (co)limits and full exact-functor/Kan adjunction.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proposition 6.1.2 and Remark 6.1.3, pp. 116–117.
