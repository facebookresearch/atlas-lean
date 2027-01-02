# Solutions of the partial-derivative system are singular points of the Fermat quartic pencil

Let $f$ be a homogeneous polynomial of degree four in $x,y,z$ with complex coefficients, allowing
the zero polynomial. For $t\in\mathbb C$ set

$$
F_t=(1-t)f+t(x^4+y^4+z^4).
$$

Write $\partial_j$ for formal differentiation with respect to the $j$-th variable in the order
$x,y,z$. If $t\in\mathbb C$ satisfies $t\ne 1$ and $v=(v_1,v_2,v_3)\in\mathbb C^3\setminus\{0\}$
satisfies

$$
(1-t)(\partial_j f)(v)+4t v_j^3=0\qquad (j=1,2,3),
$$

then $F_t(v)=0$ and $(\partial_j F_t)(v)=0$ for $j=1,2,3$, so $[v]\in\mathbb P^2(\mathbb C)$ is
singular for $F_t$. When $f=0$ and $t=0$, $F_0$ is identically zero and every
$[v]\in\mathbb P^2(\mathbb C)$ satisfies both the system and singularity.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)

## Proof depends on

- Termwise differentiation of monomials and Euler's identity for homogeneous degree-four
  polynomials over $\mathbb C$ (plain text).

## Sources

- The linked pages fix the polynomial and projective conventions. The statement and its proof
  are derived here.
