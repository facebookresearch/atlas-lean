# Three-square representations of a smooth nonnegative quartic

Let $f\in\mathbb R[x,y,z]$ be homogeneous of degree four and nonnegative on $\mathbb R^3$. Suppose the projective plane curve $Q$ defined by $f=0$ is smooth over $\mathbb C$: at each nonzero complex zero of $f$, at least one first partial derivative is nonzero.

Consider triples of real homogeneous quadratic forms $(p,q,r)$ satisfying the polynomial identity

$$
f=p^2+q^2+r^2.
$$

Two triples are equivalent when they span the same subspace of complex quadratic forms. Let $J$ be the Jacobian of $Q$ and $J(\mathbb R)^0$ the connected component of the identity in its real points with their real Lie group topology.

The equivalence classes correspond bijectively to the eight points $u\in J(\mathbb R)$ with $2u=0$ and $u\notin J(\mathbb R)^0$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Jacobian of a smooth proper curve](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/jacobian.md), for the Jacobian over the reals.
- The real points have a group law and a topology. The condition $2u=0$ means $u+u$ is the identity.

## Proof depends on

- [Genus of a smooth proper curve](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md), for the genus of the smooth plane quartic, which is three.
- The complex correspondence uses divisor classes of order two and Riemann–Roch on the curve (Proposition 2.1).
- The boundary map from conjugation-invariant divisor classes to the real Brauer group detects the sign in a real representation. On the real Jacobian its kernel is the identity component (§3).
- The real Jacobian has two components and the identity component is a product of three circles (§3).

## Expansion

Separate the correspondence over $\mathbb C$ from the descent to signed representations. Identify the classes giving a sum of real squares by the sign test before counting the points killed by two outside the identity component. Do not impose a real zero.

## Sources

- Victoria Powers, Bruce Reznick, Claus Scheiderer and Frank Sottile, [*A new approach to Hilbert’s theorem on ternary quartics*](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.09.014.pdf), *C. R. Acad. Sci. Paris, Ser. I* 339 (2004), 617–620, §1, equation (1), equivalence by linear span and Theorem 1.1, p. 618; §2, Proposition 2.1, pp. 618–619; §3, the sign test and the count, pp. 619–620.
- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), version 6.10 (11 November 2024), Exercise 6-1, p. 159, for the singularity test.
- Mathlib, [`connectedComponent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L495-L496 "connectedComponent") for the connected component.
