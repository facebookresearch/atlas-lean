# Density of nonnegative quartics with smooth complex curve

Consider the real vector space of homogeneous polynomials of degree four in $x,y,z$, with the Euclidean topology on the coefficients. Let $C$ be the subset of forms nonnegative on $\mathbb R^3$. It includes the zero form.

The forms $f\in C$ for which $f=0$ defines a smooth curve in $\mathbb P^2(\mathbb C)$ are dense in $C$. Here smoothness means that no nonzero complex triple makes $f$ and all three first partial derivatives vanish.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- Projection from the product of the complex projective plane with the complex affine line to the line takes Zariski closed sets to Zariski closed sets.
- [A polynomial over an integral domain has at most as many roots as its degree](../../card-roots-le-degree.md), for nonzero univariate polynomials in the parameter of a pencil.
- A convex combination of nonnegative forms is nonnegative.

## Expansion

Separate the singularity conditions in the pencil through the given form and $x^4+y^4+z^4$ from the projection to the parameter line. Check smoothness at the latter endpoint and approximate along the real segment, including when the given form is zero.

## Sources

- Victoria Powers, Bruce Reznick, Claus Scheiderer and Frank Sottile, [*A new approach to Hilbert’s theorem on ternary quartics*](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.09.014.pdf), *C. R. Acad. Sci. Paris, Ser. I* 339 (2004), 617–620, §1, first paragraph, p. 618, for density in the nonnegative cone.
- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), version 6.10 (11 November 2024), Exercise 6-1, p. 159, for the singularity test; Definition 7.1, p. 161, and Theorem 7.22, p. 164, for closedness of the projection.
- Mathlib, [`MvPolynomial.IsHomogeneous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L46-L47 "MvPolynomial.IsHomogeneous"), [`MvPolynomial.eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L255-L256 "MvPolynomial.eval") and [`MvPolynomial.pderiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L60-L62 "MvPolynomial.pderiv") for homogeneity, evaluation and partial derivatives; [`Polynomial.finite_setOfPred_isRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L153-L156 "Polynomial.finite_setOfPred_isRoot") for finiteness of the exceptional roots.
