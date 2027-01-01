# The kernel of an extreme functional not given by evaluation

Take $(n,d)=(3,3)$ or $(4,2)$. Write $H_j$ for the real vector space of homogeneous polynomials of degree $j$ in $n$ variables. Let $\Sigma\subseteq H_{2d}$ consist of finite sums of squares of elements of $H_d$. Its dual cone $\Sigma^*$ consists of real linear functionals on $H_{2d}$ nonnegative on $\Sigma$. A nonzero $\ell\in\Sigma^*$ spans an extreme ray if each decomposition $\ell=\ell_1+\ell_2$ with $\ell_i\in\Sigma^*$ has both terms in $\mathbb R_{\ge0}\ell$.

Let $\ell$ span an extreme ray of $\Sigma^*$ and suppose it is not a positive multiple of evaluation at a real point. For $q,r\in H_d$ set $Q_\ell(q)=\ell(q^2)$ and $B_\ell(q,r)=\ell(qr)$. Write

$$
W_\ell=\{q\in H_d:B_\ell(q,r)=0\text{ for every }r\in H_d\}.
$$

Then $W_\ell$ has real dimension $n$ and its elements have no common zero in $\mathbb{CP}^{n-1}$. The rank of $Q_\ell$, measured by its associated bilinear form $B_\ell$, is $\dim H_d-n$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md) with weight one on every variable.
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [Linear map](../../../modules/linear-map.md)
- [Rank of a bilinear form](../../../../LinearAlgebra/bilinear-and-quadratic-forms/rank-of-a-bilinear-form/bilin-form-rank.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)
- The description of the dual cone by positive semidefinite quadratic forms, maximality of the kernel on an extreme ray, and the identification of rank-one functionals with scaled evaluations.
- The socle degree of a homogeneous system of parameters and the perfect pairing in the resulting graded quotient.

## Expansion

Separate the exclusion of common zeros from the dimension argument. For the latter, formalize the choice of parameters in the kernel and the degree $2d$ pairing used in the proof of Theorem 2.7. Keep the real kernel distinct from its complexification.

## Sources

- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://arxiv.org/pdf/1010.3465v2), arXiv:1010.3465v2 (8 February 2012), Lemma 2.1, p. 4, Lemma 2.2 and Corollary 2.3, p. 5, Lemma 2.4 and §2.1 including Theorem 2.5, p. 6, and Lemma 2.6, equation (2.1), Theorem 2.7 and its proof, p. 7. The [arXiv listing](https://arxiv.org/abs/1010.3465v2) states that the paper was accepted to the *Journal of the AMS* (arXiv:1010.3465v2, listing read 19 December 2026).
- Mathlib: [QuadraticMap.associated_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/QuadraticForm/Basic.lean#L858 "QuadraticMap.associated_apply") for polarization and [MvPolynomial.homogeneousSubmodule_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L115 "MvPolynomial.homogeneousSubmodule_mul") for the degree of products.
