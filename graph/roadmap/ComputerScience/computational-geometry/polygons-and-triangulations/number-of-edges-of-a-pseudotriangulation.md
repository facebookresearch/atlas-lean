# Number of edges of a pseudotriangulation

Let $S$ be a set of $n \ge 3$ points in the plane, no three on a line, and let a [pseudotriangulation](pseudotriangulations-of-a-planar-point-set.md) of $S$ be given that is not pointed at exactly $q$ points of $S$. Then it has

$$
2n - 3 + q \ \text{ edges} \qquad\text{and}\qquad n - 2 + q \ \text{ pseudotriangles}.
$$

The set $S$ has a pointed pseudotriangulation. So the pseudotriangulations of $S$ with the fewest edges are exactly the pointed ones, and they have $2n - 3$ edges.

## Depends on

- [Pseudotriangulations of a planar point set](pseudotriangulations-of-a-planar-point-set.md)

## Proof depends on

- [Euler's formula for connected plane graphs](../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-for-connected-plane-graphs.md)

## Expansion

This is a known fact. First compare it with Theorem 2.5 and the remark after it in G. Rote, F. Santos and I. Streinu, *Pseudo-triangulations: a survey*, Contemporary Mathematics 453 (2008) (not read; unverified), and with I. Streinu, *Pseudo-triangulations, rigidity and motion planning*, Discrete and Computational Geometry (2005) (not read; unverified). A good expansion separates the count of the angles smaller than $\pi$, of which each pseudotriangle has three, from the construction of a pointed pseudotriangulation by adding the points from left to right.

## Related topics

- [Number of triangles and edges of a triangulation](../delaunay-triangulations/number-of-triangles-and-edges-of-a-triangulation.md): the case in which only the vertices of the convex hull are pointed.

## Sources

- The proof given with this page is derived here; the fact is known, see the Expansion.
