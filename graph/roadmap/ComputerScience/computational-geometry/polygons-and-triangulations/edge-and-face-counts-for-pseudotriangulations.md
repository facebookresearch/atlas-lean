# Edge and face counts for pseudotriangulations

Let $S$ be a set of $n\ge 3$ points in the plane with no three collinear. In a pseudotriangulation of $S$, let $q$ be the number of points at which it is not pointed. Write $e$ for the number of distinct edges, including hull sides, and $p$ for the number of pseudotriangles, excluding the unbounded face. Then

$$
e=2n-3+q,\qquad p=n-2+q.
$$

## Depends on

- [Pseudotriangulations of a planar point set](pseudotriangulations-of-a-planar-point-set.md)

## Proof depends on

- [Plane graph of a pseudotriangulation](plane-graph-of-a-pseudotriangulation.md)
- [Counting angles smaller than π in a pseudotriangulation](small-angles-in-a-pseudotriangulation.md)
- [Euler's formula for connected plane graphs](../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-for-connected-plane-graphs.md)

## Expansion

To verify the derivation of these known counts, check that Euler's formula counts $p+1$ faces, including the exterior, and that the angle count subtracts one sector at each of the $n-q$ pointed vertices. Check that the two identities give both formulas.

## Related topics

- [Number of triangles and edges of a triangulation](../delaunay-triangulations/number-of-triangles-and-edges-of-a-triangulation.md) gives the ordinary triangulation case, in which precisely the hull vertices are pointed.

## Sources

The proof is derived here. The following references are for comparison.

- Theorem 2.5 and the remark after it in G. Rote, F. Santos and I. Streinu, *Pseudo-triangulations: a survey*, Contemporary Mathematics 453 (2008) (not read; unverified).
- I. Streinu, *Pseudo-triangulations, rigidity and motion planning*, Discrete and Computational Geometry (2005) (not read; unverified).
