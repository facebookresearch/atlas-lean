# An extreme ray separating a nonnegative form from sums of squares

Take $(n,d)=(3,3)$ or $(4,2)$. Write $H_j$ for the real vector space of homogeneous polynomials of degree $j$ in $n$ variables. Let $\Sigma\subseteq H_{2d}$ consist of finite sums of squares of elements of $H_d$. Its dual cone $\Sigma^*$ consists of real linear functionals on $H_{2d}$ nonnegative on $\Sigma$. A nonzero $\ell\in\Sigma^*$ spans an extreme ray if each decomposition $\ell=\ell_1+\ell_2$ with $\ell_i\in\Sigma^*$ has both terms in $\mathbb R_{\ge0}\ell$.

Suppose $p\in H_{2d}$ is nonnegative on $\mathbb R^n$ and does not belong to $\Sigma$. Then some $\ell$ spanning an extreme ray of $\Sigma^*$ satisfies $\ell(p)<0$. This $\ell$ is not a positive multiple of evaluation at any real point.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [Linear map](../../../modules/linear-map.md)

## Proof depends on

- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md) with weight one on every variable.
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- Closedness, convexity and full dimension of the cone of sums of squares, and strict separation of a point from a closed convex set.
- [Krein–Milman theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-milman.md)
- Passage between a compact base of the dual cone and its extreme rays.

## Expansion

Establish the cone properties from §1.1. Formalize normalization at an interior point, compactness of the resulting section of the dual cone and the choice of an extreme point with negative value on $p$.

## Sources

- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://arxiv.org/pdf/1010.3465v2), arXiv:1010.3465v2 (8 February 2012), §1.1, p. 2, the dual cone on p. 4 and the opening of the proof of Theorems 1.1 and 1.2 in §5, p. 13. The [arXiv listing](https://arxiv.org/abs/1010.3465v2) states that the paper was accepted to the *Journal of the AMS* (arXiv:1010.3465v2, listing read 19 December 2026).
- Mathlib: [geometric_hahn_banach_point_closed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L223 "geometric_hahn_banach_point_closed") for separation before selecting an extreme ray.
