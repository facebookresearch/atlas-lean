# Limits and colimits of hermitian categories

$Cat_{h}$ admits all small limits and colimits, preserved by $Cat_{h}$→$Cat_{\mathrm{ex}}$. If $C_{infinity}$ is the underlying limit and $r_{k}$:$C_{infinity}$→$C_{k}$ are its maps, the limit structure is $lim_{k}$ $r_{k}$^*$Q_{k}$. If $C_{infinity}$ is the underlying colimit and $i_{k}$:$C_{k}$→$C_{infinity}$ its maps, the colimit structure is $colim_{k}$ ($i_{k}$)_!$Q_{k}$. Both functor limits and colimits are computed pointwise.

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

1. Identify restriction and left Kan transport in the fibration of forms.
2. Construct limits by restricting along the limit projections and colimits by extension along the colimit inclusions.
3. Bound indexing and ambient universe in both formulas.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proposition 6.1.2 and Remark 6.1.3, pp. 116–117.
