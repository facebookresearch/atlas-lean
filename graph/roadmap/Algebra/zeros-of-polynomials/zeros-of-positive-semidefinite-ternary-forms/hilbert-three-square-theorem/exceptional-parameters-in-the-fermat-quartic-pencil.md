# A bound on the singular parameters of a quartic pencil

Let $f$ be a homogeneous polynomial of degree four in $x,y,z$ with complex coefficients,
allowing the zero polynomial. For $t\in\mathbb C$ set

$$
F_t=(1-t)f+t(x^4+y^4+z^4).
$$

Let $E_f$ be the projection onto the parameter line of the set of pairs
$([v],t)\in\mathbb P^2(\mathbb C)\times\mathbb C$ such that $F_t$ and its three first
partial derivatives vanish at a nonzero representative $v$ of $[v]$.

Then $E_f$ has at most $36$ distinct elements.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)

## Proof depends on

- [A singular point in a Fermat quartic pencil satisfies the partial-derivative system](singular-point-in-fermat-quartic-pencil-implies-partial-system.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [The rank of a matrix is the largest order of a nonzero minor](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-is-the-largest-order-of-a-nonzero-minor.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../card-roots-le-degree.md)

## Expansion

Check the determinant built from degree-seven monomials in the commit message. Its zero set need only contain the exceptional parameters, not equal them.

## Sources

The linked pages fix the polynomial and projective conventions. The bound on the projection is derived here.
