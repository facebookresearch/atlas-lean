# Tensoring a hermitian category

For hermitian (C,Q) and small I, use the finite-limit envelope $C_{I}$ of cofree $I^{\mathrm{op}}$-diagrams in Pro(C). If $Q_{tilde}$ is the pro-extension of Q, define $Q_{I}$(F)=$colim_{i∈I}$$Q_{tilde}$(F(i)), where F:$I^{\mathrm{op}}$→Pro(C) and contravariance makes the displayed diagram I-indexed. Then (C,Q)_I=($C_{I}$,$Q_{I}$) is the tensor. The bilinear and linear parts are the corresponding colimits of the pro-extended parts. This is a concrete Kan-extension construction without idempotent completion.

## Construction

The displayed functor is quadratic because each evaluation is exact and quadratic functors are closed under colimits. The cofree generators and the coend formula identify it with the left Kan extension of Q from C×I along the generator inclusion. Thus the optional 2-excisive approximation in the initial definition is unnecessary. This gives the actual structure before any universal-property claim.

## Depends on

- [The finite-limit envelope of cofree diagrams](../stable-completions/stable-finite-limit-diagram-envelope.md)
- [Extending quadratic functors to pro-objects](../stable-completions/quadratic-pro-extension.md)
- [Limits and colimits of quadratic functors](../quadratic-structures/quadratic-functor-category-stability.md)
- [The linear part of a quadratic functor](../quadratic-structures/quadratic-linear-part.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Evaluate the left Kan extension along the cofree-generator functor.
2. Compare its value with the colimit of the pointwise forms.
3. Check quadraticity and the structure transformation on generators and finite limits.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Construction 6.4.1 and Proposition 6.4.3 with proof, pp. 131–133.
