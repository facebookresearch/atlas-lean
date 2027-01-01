# A nine-point certificate for a nonnegative ternary sextic

Let $H_d$ be the real vector space of homogeneous polynomials of degree $d$ in three variables. Write $\Sigma$ for the cone in $H_6$ consisting of finite sums of squares of elements of $H_3$. Suppose $p\in H_6$ is nonnegative on $\mathbb R^3$ but $p\notin\Sigma$.

There are two cubics $q_1,q_2\in H_3$ whose projective curves meet transversely in nine distinct points $\gamma_1,\ldots,\gamma_9\in\mathbb{CP}^2$. All nine are real, or exactly two are nonreal and conjugate to one another. For nonzero vector representatives $z_i\in\mathbb C^3$ of the $\gamma_i$, there are weights $\mu_i\in\mathbb C$ such that

$$
\ell(f)=\sum_{i=1}^9\mu_i f(z_i)\qquad(f\in H_6)
$$

is a real-valued, real-linear functional satisfying $\ell(s)\ge0$ for every $s\in\Sigma$ and $\ell(p)<0$. The nine points are common zeros of $q_1$ and $q_2$; they need not be zeros of $p$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [Linear map](../../../modules/linear-map.md)
- [An extreme ray separating a nonnegative form from sums of squares](separating-extreme-ray.md)
- [The kernel of an extreme functional not given by evaluation](kernel-of-an-extreme-functional.md)
- [A transverse intersection from a system of parameters](transverse-members-of-a-system-of-parameters.md)
- [Recovering the evaluation weights from the Cayley–Bacharach relation](recovering-the-evaluation-weights.md)
- [At most one nonreal conjugate pair in a kernel intersection](nonreal-points-of-the-kernel-intersection.md)

## Proof depends on

- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md) with weight one on every variable.
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- Extension of independent vectors to a basis and evaluation of a homogeneous polynomial after rescaling a vector representative.

## Sources

- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://arxiv.org/pdf/1010.3465v2), arXiv:1010.3465v2 (8 February 2012), §1.1 and Theorem 1.1, p. 2, Theorem 2.7 and Lemma 2.8, pp. 7–8, Lemma 4.1, pp. 11–12, and Corollary 4.4 and the proof of Theorem 1.1 in §5, p. 13. The [arXiv listing](https://arxiv.org/abs/1010.3465v2) states that the paper was accepted to the *Journal of the AMS* (arXiv:1010.3465v2, listing read 19 December 2026).
- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://doi.org/10.1090/S0894-0347-2012-00733-4), *J. Amer. Math. Soc.* **25** (2012), no. 3, 617–635 (not read; unverified).
- Mathlib: [MvPolynomial.homogeneousSubmodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L87 "MvPolynomial.homogeneousSubmodule") for the spaces of forms.
