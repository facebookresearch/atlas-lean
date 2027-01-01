# Affine centralizer of the coordinate swap

Let $K$ be any field. In the group of invertible affine polynomial maps in $x,y,z$
over $K$, the maps commuting under substitution with $\pi=(y,x,z)$ are precisely
those of the form

$$
(ax+by+cz+d,\ bx+ay+cz+d,\ e(x+y)+uz+v)
$$

with $a,b,c,d,e,u,v\in K$ and

$$
(a-b)\big((a+b)u-2ce\big)\ne0.
$$

These are formal polynomial identities, including in characteristic two.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [A proper subgroup between the affine and tame groups in three variables](proper-intermediate-subgroup.md)
- [Centralizer of a subset of a group](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md): compare coefficients in one variable at a time over the polynomial ring in the remaining variables.

## Expansion

Compare the first two coordinates after swapping the variables, then impose
symmetry on the last coordinate. Check invertibility without dividing by two.

## Sources

The coefficient comparison is derived here. For the maps see E. Edo and D. Lewis,
*The affine automorphism group of $\mathbb A^3$ is not a maximal subgroup of the
tame automorphism group*, §3.2, DOI 10.1307/mmj/1441116658.
