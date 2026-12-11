# Gcd tests for lattice segments and triangles

Let $u,v\in\mathbb Z^2$ be distinct. The segment joining them is integrally indecomposable if and only if the gcd of the two coordinates of $u-v$ is $1$.

For three noncollinear lattice points $u,v,w$, the triangle they span is integrally indecomposable if and only if

$$\gcd\bigl(|u_1-v_1|,|u_2-v_2|,|u_1-w_1|,|u_2-w_2|\bigr)=1.$$

This is one gcd across all four coordinates. It does not require every edge to be primitive. These equivalences concern the shapes; the implication from indecomposability to polynomial irreducibility remains one-way.

## Depends on

- [Integral Minkowski decompositions](integral-decomposition.md)
- [Lattice points in the plane](../../../../Geometry/discrete-geometry/part-01/pick-s-theorem/to-plane.md)
- [Primitive directions and the edge sequence of a lattice polygon](oriented-lattice-edges.md)
- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)

## Proof depends on

- [Primitive directions and the edge sequence of a lattice polygon](oriented-lattice-edges.md)
- [Integral summands from closed selections of edge vectors](closed-edge-selections.md)
- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md)

## Expansion

For a segment the two summands must also run in its direction; split its length in primitive lattice steps. In a triangle the three boundary displacements have a unique linear relation up to scaling, so any closed edge selection uses one common fraction of the three edge lengths. Identify the common denominator allowed by the lattice with the common divisor of the two displacement vectors. This gives the planar specializations without assuming that the lattice triangle is unimodular.

## Sources

- The segment and triangle cases of Gao’s construction recalled in S. Gao and A. G. B. Lauder, [*Decomposition of Polytopes and Polynomials*](https://arxiv.org/pdf/math/0012099v1), arXiv:math/0012099v1 (12 December 2000), §3, Theorem 7 and the discussion immediately following Theorem 8, p. 8. Published in *Discrete & Computational Geometry* 26 (2001), 89–104.
