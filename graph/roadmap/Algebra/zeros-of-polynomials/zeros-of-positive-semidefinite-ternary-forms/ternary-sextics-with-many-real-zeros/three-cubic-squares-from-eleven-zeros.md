# Eleven real projective zeros of a nonnegative ternary sextic

Let $p\in\mathbb R[x,y,z]$ be homogeneous of degree six and nonnegative on $\mathbb R^3$. Write $Z$ for the set of $[a:b:c]\in\mathbb{RP}^2$ such that $p(a,b,c)=0$. If $Z$ contains at least eleven distinct points, then $Z$ is infinite and there exist real homogeneous cubic forms $u,v,w\in\mathbb R[x,y,z]$ satisfying the polynomial identity

$$
p=u^2+v^2+w^2.
$$

The eleven points are counted without multiplicity. Nonzero vectors that differ by a nonzero real scalar represent just one point; the origin does not represent a point.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [The projective zero threshold and a sign-changing square factor](projective-zero-threshold-and-square-factors.md)

## Proof depends on

- [Hilbert’s three-square theorem for ternary quartics](../hilbert-three-square-theorem/three-squares-for-nonnegative-quartics.md)
- [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md) with weight one on every variable.
- [A polynomial over an integral domain has at most as many roots as its degree](../../card-roots-le-degree.md)
- The degree of a product of nonzero forms, continuity of polynomial evaluation, and the identification of quadratic polynomials with quadratic forms in the homogeneous degree-two case.
- Equality of polynomials from equality at all real inputs, and homogeneity of the zero polynomial for unused summands.

## Sources

- M.-D. Choi, T. Y. Lam and B. Reznick, [*Real Zeros of Positive Semidefinite Forms. I*](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0171/LOG_0008.pdf), *Math. Z.* **171** (1980), 1–26, p. 1 for the convention on projective zeros, Main Theorem (A), p. 2, Theorem 3.5, pp. 6–7, and Theorem 3.7 and its proof, p. 7. The quartic step uses Hilbert’s three-square theorem as cited there.
- Mathlib: [MvPolynomial.continuous_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/MvPolynomial.lean#L31 "MvPolynomial.continuous_eval") for evaluation, [Real.sq_sqrt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L177 "Real.sq_sqrt") for nonnegative diagonal weights and constants, [MvPolynomial.funext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Funext.lean#L82 "MvPolynomial.funext") for passage to a polynomial identity, and [MvPolynomial.isHomogeneous_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L161 "MvPolynomial.isHomogeneous_zero") for zero summands.
