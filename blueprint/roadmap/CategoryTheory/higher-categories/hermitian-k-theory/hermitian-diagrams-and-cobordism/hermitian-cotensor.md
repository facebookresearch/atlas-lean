# Cotensoring a hermitian category

For a small infinity-category I and hermitian (C,Q), define (C,Q)^I=(Fun(I,C),Q^I) with Q^I(F)=lim_{i∈I^op}Q(F(i)). Its bilinear part is the same limit of B_Q(F(i),G(i)). This is a hermitian category. If Q is nondegenerate and C has the required (I_{i/})^op-indexed limits, its represented duality is (D^I F)(i)=lim_{(i→j)∈(I_{i/})^op}D_Q(F(j)). Perfectness is not automatic for arbitrary I.

## Construction

Quadratic functors and cross effects are closed under the pointwise limit construction. Represent the bilinear functor by right Kan extension of the pointwise dual using the twisted-arrow source map. The stated comma-category limits are exactly those required for this Kan extension; this computes the represented duality without asserting bidual equivalence for arbitrary I.

## Depends on

- [Hermitian infinity-categories](../duality-and-forms/hermitian-infinity-category.md)
- [The duality represented by a nondegenerate bilinear functor](../duality-and-forms/represented-bilinear-duality.md)
- [Limits and colimits of quadratic functors](../quadratic-structures/quadratic-functor-category-stability.md)
- [The pro-completion of a small stable category](../stable-completions/stable-pro-completion.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)

## Expansion

1. Preserve original stable/spectral native model, action and Grothendieck/frontier debt.
2. Actual Cat-valued monoid/action and internal hermitian functor constructors.
3. Cofree Kan/twisted-arrow/natural-transformation finite envelope proof inputs.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Construction 6.3.1, Proposition 6.3.2 and Warning 6.3.7, pp. 126–129.
