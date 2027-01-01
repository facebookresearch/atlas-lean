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

- [Summands of a cone over a point or segment](summands-of-a-cone-over-a-point-or-segment.md), with apex $u$ and direction vectors from $u$ to the other vertices.
- [Integral scales of a lattice cone over a point or segment](integral-scales-of-a-lattice-cone.md), to decide whether a scale strictly between zero and one is available.

## Expansion

Compare the two specializations with Gao–Lauder, Theorem 7, p. 8. In the triangle
case check the joint gcd condition when an individual edge is not primitive, for
example for vertices $(0,0),(2,0),(0,3)$.

## Related results

- [Integral summands from closed selections of edge vectors](closed-edge-selections.md), for the alternative polygon test in dimension two.

## Sources

- The segment and triangle cases of the cone construction in S. Gao, *Absolute irreducibility of polynomials via Newton polytopes*, Journal of Algebra 237 (2001), no. 2, 501–520, doi:10.1006/jabr.2000.8586, in the section giving that construction (§4 of the author’s preprint) (not read; unverified).
- The segment and triangle cases of Gao’s construction recalled in S. Gao and A. G. B. Lauder, [*Decomposition of Polytopes and Polynomials*](https://arxiv.org/pdf/math/0012099v1), arXiv:math/0012099v1 (12 December 2000), §3, Theorem 7 and the discussion immediately following Theorem 8, p. 8. Published in *Discrete & Computational Geometry* 26 (2001), 89–104.
