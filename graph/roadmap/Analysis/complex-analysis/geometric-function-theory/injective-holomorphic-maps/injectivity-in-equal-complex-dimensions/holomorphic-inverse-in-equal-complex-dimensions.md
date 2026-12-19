# A holomorphic bijection between open sets of equal complex dimension has holomorphic inverse

Let $U,V\subseteq\mathbb C^n$ be open, with $n\ge1$, and let $F:U\to V$ be a bijective holomorphic map. Its set-theoretic inverse $F^{-1}:V\to U$ is holomorphic. In particular $F$ is biholomorphic; no regularity of the inverse is assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Bijective function](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Biholomorphic maps between open sets of the plane](../../riemann-mapping-theorem/is-biholomorphic-on.md): in any dimension the term means that the map and its inverse are holomorphic.

## Proof depends on

- [Injectivity forces the complex Jacobian to be nonzero in equal dimensions](jacobian-of-an-injective-holomorphic-map-in-equal-dimensions.md): the complex derivative is an isomorphism at every source point.
- [Holomorphic functions of several variables are smooth](../../../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): holomorphicity gives the real differentiability and continuity of the derivative needed for the real inverse function theorem.
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md): locally the real derivative of the inverse is the inverse of the complex-linear derivative of $F$, and hence is complex-linear. This gives a holomorphic inverse on a neighborhood of each image point. Bijectivity identifies every local inverse with the restriction of the same $F^{-1}$.

## Related topics

- [A bijective holomorphic map of one-dimensional complex manifolds is biholomorphic](../exists-homeomorph-of-bijective.md): the manifold statement is for complex dimension one, while here the chart spaces are open subsets of $\mathbb C^n$ for any $n\ge1$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=43), version 4.5 (December 9, 2026), §1.6, final assertion of Theorem 1.6.6, pp. 43–44. The local inverse follows from the implicit function theorem in §1.3, Theorem 1.3.8, p. 32; Proposition 1.3.7 on p. 31 identifies the real determinant with the squared modulus of the complex determinant.
