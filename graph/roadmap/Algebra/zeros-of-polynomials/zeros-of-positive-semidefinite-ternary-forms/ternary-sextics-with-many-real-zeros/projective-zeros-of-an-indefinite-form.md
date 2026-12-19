# Infinitely many projective zeros of a sign-changing form

Let $n\ge3$ be an integer and let $f\in\mathbb R[x_1,\ldots,x_n]$ be homogeneous. A real projective zero is a line through the origin in $\mathbb R^n$ on which $f$ vanishes, counted once regardless of multiplicity.

If $f$ takes both a positive and a negative value, it has infinitely many real projective zeros. Equivalently, if there are only finitely many such zeros, then $f$ or $-f$ is nonnegative on all of $\mathbb R^n$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)

## Proof depends on

- [Affine coordinates of a projective point](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/affine-cone-coord.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- Continuity of polynomial evaluation and the existence of infinitely many disjoint parallel segments between two open balls in an affine space of dimension at least two.

## Sources

- M.-D. Choi, T. Y. Lam and B. Reznick, [*Real Zeros of Positive Semidefinite Forms. I*](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0171/LOG_0008.pdf), *Math. Z.* **171** (1980), 1–26, p. 1 for the counting convention and Proposition 2.5 with its proof, p. 4.
- Mathlib: [MvPolynomial.continuous_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/MvPolynomial.lean#L31 "MvPolynomial.continuous_eval") for continuity.
