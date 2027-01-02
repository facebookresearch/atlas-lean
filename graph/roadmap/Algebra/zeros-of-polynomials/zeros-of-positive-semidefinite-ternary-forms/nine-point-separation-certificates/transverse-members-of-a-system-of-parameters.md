# A transverse intersection from a system of parameters

Let $n\ge 2$ and $d\ge 1$ be integers. Suppose $p_1,\ldots,p_n$ are real homogeneous polynomials of degree $d$ in $n$ variables with no common zero in $\mathbb{CP}^{n-1}$.

There are $n-1$ forms $f_1,\ldots,f_{n-1}$ in their real linear span whose common zeros in $\mathbb{CP}^{n-1}$ are exactly $d^{n-1}$ distinct points. The intersection is transverse: in an affine chart at each point, the differentials of the $n-1$ dehomogenized equations are linearly independent over $\mathbb C$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Affine coordinates of a projective point](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/affine-cone-coord.md)

## Proof depends on

- Bertini’s smoothness theorem for a linear system without base points, and the algebraic condition for failure of transversality.
- The polynomial identity principle over the reals.
- [Bézout's theorem (with multiplicity)](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/bezout-multiplicity.md)
- [Intersection multiplicity at a projective point](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/intersection-multiplicity.md)
- Multiplicity one at a transverse intersection.

## Expansion

Formalize the successive smooth sections in Lemma 2.8. Treat the passage from complex to real coefficients separately, then verify the local multiplicities for the point count.

## Sources

- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://arxiv.org/pdf/1010.3465v2), arXiv:1010.3465v2 (8 February 2012), the definition of a sequence of parameters in §2.1, p. 6, and Lemma 2.8 with proof, pp. 7–8. The [arXiv listing](https://arxiv.org/abs/1010.3465v2) states that the paper was accepted to the *Journal of the AMS* (arXiv:1010.3465v2, listing read 19 December 2026).
- Mathlib: [MvPolynomial.funext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Funext.lean#L82 "MvPolynomial.funext") for polynomial identities over an infinite field.
