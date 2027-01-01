# Affine centralizer of the triangular map

Let $K$ be any field and put

$$
\beta=(x+y^2(y+z^2)^2,\ y+z^2,\ z).
$$

An invertible affine polynomial map $\alpha$ in $x,y,z$ over $K$ satisfies
$\alpha\circ\beta=\beta\circ\alpha$ as formal maps if and only if

$$
\alpha=(u^8 x+cz+d,\ u^2 y,\ uz)
\qquad(u\in K^\times,\ c,d\in K).
$$

The first coordinate may contain a translation and a multiple of $z$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [A proper subgroup between the affine and tame groups in three variables](proper-intermediate-subgroup.md)
- [Centralizer of a subset of a group](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md): compare coefficients in one variable at a time over the polynomial ring in the remaining variables.

## Expansion

Start with the last coordinate and proceed backwards. Compare the pure fourth
power of $y$ and the pure square of $z$ in the first coordinate. Check the result
by substitution over fields of characteristic two as well.

## Sources

The coefficient comparison is derived here. For the maps see E. Edo and D. Lewis,
*The affine automorphism group of $\mathbb A^3$ is not a maximal subgroup of the
tame automorphism group*, §3.2, DOI 10.1307/mmj/1441116658.
