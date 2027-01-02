# Primitive directions and the edge sequence of a lattice polygon

Let $P\subset\mathbb R^2$ be a two-dimensional convex lattice polygon. List its vertices clockwise as $v_0,\ldots,v_{m-1}$ and put $v_m=v_0$. For $1\le i\le m$, write $v_i-v_{i-1}=(a_i,b_i)=n_i e_i$, where

$$n_i=\gcd(|a_i|,|b_i|),\qquad e_i=(a_i/n_i,b_i/n_i).$$

The integer $n_i$ is positive and the coordinates of $e_i$ are relatively prime. The ordered vectors give the edge sequence; its sum is zero. Once the initial point is fixed, successive partial sums recover the vertices. Thus the sequence records the polygon up to translation, not its absolute position in the plane. Zero vectors may be inserted to align missing directions when comparing summands.

## Depends on

- [Edge Vectors](../../../../ComputerScience/computational-geometry/minkowski-sums/edge-vectors.md)
- [Convex polygons](../../../../Geometry/convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-polygon.md)
- [Lattice polygon](../../../../Geometry/discrete-geometry/part-01/pick-s-theorem/lat-poly.md)
- [Lattice points in the plane](../../../../Geometry/discrete-geometry/part-01/pick-s-theorem/to-plane.md)
- [Cyclically adjacent indices](../../../../Geometry/discrete-geometry/part-01/pick-s-theorem/adjacent.md)

## Proof depends on

- [The greatest common divisor as an integer linear combination](../../../../NumberTheory/primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/b-zout-coefficients-computed-by-the-euclidean-al/an-integer-linear-combination-equal-to-the-great.md)

## Sources

- S. Gao and A. G. B. Lauder, [*Decomposition of Polytopes and Polynomials*](https://arxiv.org/pdf/math/0012099v1), arXiv:math/0012099v1 (12 December 2000), §4.1, pp. 12–13, conventions preceding Lemma 13. Published in *Discrete & Computational Geometry* 26 (2001), 89–104.
