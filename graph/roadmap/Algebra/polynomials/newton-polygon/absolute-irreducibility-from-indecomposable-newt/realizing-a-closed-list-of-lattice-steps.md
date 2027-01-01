# Realizing a closed list of lattice steps

Let $w_1,\ldots,w_m\in\mathbb Z^2$ sum to zero. After zero steps are removed,
assume the remaining vectors point along distinct rays listed in clockwise
cyclic order. Put $x_0=0$, $x_j=\sum_{i=1}^j w_i$ and
$C=\operatorname{conv}\{x_0,\ldots,x_m\}$.

If the steps span the plane, $C$ is a convex lattice polygon. Its maximal
clockwise edges are exactly the segments from $x_{i-1}$ to $x_i$ for nonzero
$w_i$, in the listed cyclic order. If the steps span a line, the nonzero steps
are a pair $w,-w$ and $C$ is the segment traversed in both directions. If all
steps vanish, $C$ is a point.

With these conventions the list determines the resulting lattice polytope up
to translation by a lattice vector.

## Depends on

- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)
- [Convex polygons](../../../../Geometry/convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-polygon.md)
- [Primitive directions and the edge sequence of a lattice polygon](oriented-lattice-edges.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [Exposed subsets as complete sets of maximisers](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/exposed-subsets/exposed-subsets-as-complete-sets-of-maximisers.md)
- [Extreme points of a convex hull lie in the generating set](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/extreme-points-of-convex-hull-lie-in-generating-set.md)

## Expansion

For each nonzero step project the walk onto the outward normal obtained by a
counterclockwise quarter turn. Follow the signs of the increments through one
circuit, including a possible step antiparallel to the chosen one.

## Sources

Derived from the circular order of the step directions and linear maximization
on the convex hull of finitely many points.
