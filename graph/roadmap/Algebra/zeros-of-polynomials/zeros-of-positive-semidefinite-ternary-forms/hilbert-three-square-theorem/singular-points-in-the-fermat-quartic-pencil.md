# Singular points in a pencil through the Fermat quartic

Let $f$ be a homogeneous polynomial of degree four in $x,y,z$ with complex coefficients,
allowing the zero polynomial. For $t\in\mathbb C$ set

$$
F_t=(1-t)f+t(x^4+y^4+z^4).
$$

A point $[v]\in\mathbb P^2(\mathbb C)$ with representative $v=(v_1,v_2,v_3)\ne0$
is singular for $F_t$ if $F_t(v)$ and all three first partial derivatives at $v$ vanish.
Write $\partial_j$ for formal differentiation with respect to the $j$-th variable in the order $x,y,z$.

The point is singular for $F_t$ if and only if $t\ne1$ and

$$
(1-t)(\partial_j f)(v)+4t v_j^3=0\qquad (j=1,2,3).
$$

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)

## Proof depends on

Termwise differentiation of monomials and the identity for the sum of the exponents in degree four.

## Expansion

Check the argument in the commit message for the redundant value equation and the endpoint $t=1$.

## Sources

The linked pages fix the polynomial and projective conventions. The criterion for this pencil is derived here.
