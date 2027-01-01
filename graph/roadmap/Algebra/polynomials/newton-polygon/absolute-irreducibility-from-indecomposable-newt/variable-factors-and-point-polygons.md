# Variable factors and one-point Newton polygons

Let $K$ be a field and $f\in K[X,Y]$ a nonzero polynomial. A divisor of $f$ is a polynomial
$g\in K[X,Y]$ such that $f=gh$ for some $h\in K[X,Y]$. A unit is a polynomial with a
multiplicative inverse in this ring.

Neither $X$ nor $Y$ divides $f$ if and only if the Newton polygon of every nonunit divisor
of $f$ contains at least two distinct points. A nontrivial segment is allowed. If $f$ is a
nonzero constant, it has no nonunit divisors.

## Expansion

Characterize nonzero polynomials with a singleton Newton polygon by their monomials.
Distinguish a constant unit from a monomial with a positive exponent in either variable.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Divisibility in a semigroup](../../../divisibility-and-gcd/divisibility-in-a-semigroup/statement.md)
- [Newton polygon](../newton-polygon.md)

## Proof depends on

- [Exponent vectors as points of the plane](../exponent-to-real.md)
- [Membership in the Newton support](../mem-newton-support.md)
- [The Newton support lies in the Newton polygon](../newton-support-subset-newton-polygon.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)
- [The units over a reduced ring are exactly its constant units](../../multivariate-polynomials-and-their-coefficients/units-and-nilpotents-in-multivariate-polynomials/constant-units.md)

## Sources

The equivalence is derived here. The Newton polygon is the real convex hull of the
exponents of the nonzero terms.
