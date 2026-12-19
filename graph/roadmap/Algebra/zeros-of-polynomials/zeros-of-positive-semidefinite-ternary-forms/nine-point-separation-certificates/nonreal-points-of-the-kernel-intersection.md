# At most one nonreal conjugate pair in a kernel intersection

Take $(n,d)=(3,3)$ or $(4,2)$. Write $H_j$ for the real vector space of homogeneous polynomials of degree $j$ in $n$ variables. Let $\Sigma\subseteq H_{2d}$ consist of finite sums of squares of elements of $H_d$. Its dual cone $\Sigma^*$ consists of real linear functionals on $H_{2d}$ nonnegative on $\Sigma$. Suppose $\ell$ spans an extreme ray of $\Sigma^*$ and is not a positive multiple of real point evaluation. Here extremality means $\ell\ne0$ and any two summands of $\ell$ in $\Sigma^*$ are nonnegative multiples of $\ell$.

Suppose $f_1,\ldots,f_{n-1}\in H_d$ satisfy $\ell(f_i q)=0$ for all $q\in H_d$ and all $i$, and intersect transversely in $d^{n-1}$ distinct complex projective points. All those points are real except possibly one pair of nonreal points exchanged by complex conjugation.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md) with weight one on every variable.
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [Linear map](../../../modules/linear-map.md)
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [The kernel of an extreme functional not given by evaluation](kernel-of-an-extreme-functional.md)
- [Recovering the evaluation weights from the Cayley–Bacharach relation](recovering-the-evaluation-weights.md)
- [A dimension bound for real and conjugate evaluations](dimension-of-the-real-evaluation-image.md)

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- The unique Cayley–Bacharach relation on the degree $d$ evaluations, and conjugation-compatible representatives and weights.

## Expansion

Choose real representatives for the $k$ real points and paired conjugate representatives for the $m$ nonreal pairs. Normalize the unique complex relation to be fixed under conjugation followed by exchange of paired indices, using the nonzero real or imaginary part with respect to this involution. Check that the fixed target is $\mathbb R^k\times\mathbb C^m$ as a real space and that the normalized relation cuts out one real hyperplane there. Identify the real evaluation image with this hyperplane by averaging a complex preimage of each fixed tuple with its conjugate. Compare the resulting dimension $k+2m-1$ with the bound $k+m$ from the negative directions.

## Sources

- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://arxiv.org/pdf/1010.3465v2), arXiv:1010.3465v2 (8 February 2012), Lemma 2.6, p. 7, Lemma 2.9, p. 8, Lemmas 4.1 and 4.2, pp. 11–12, and Corollaries 4.3 and 4.4, p. 13. The [arXiv listing](https://arxiv.org/abs/1010.3465v2) states that the paper was accepted to the *Journal of the AMS* (arXiv:1010.3465v2, listing read 19 December 2026).
