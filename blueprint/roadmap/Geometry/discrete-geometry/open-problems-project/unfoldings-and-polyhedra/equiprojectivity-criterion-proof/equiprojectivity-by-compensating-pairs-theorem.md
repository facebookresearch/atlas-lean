# Characterizing equiprojectivity by compensating pairs

A full-dimensional convex polytope $P\subset\mathbb R^3$ is equiprojective if and only if its set of edge–face incidences can be partitioned into compensating pairs.

This criterion recognizes equiprojectivity for a given polytope. It does not by itself give a construction of all polytopes with a prescribed number of silhouette sides.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), with an unspecified common number of sides.
- [Compensating edge–face pairs of a convex polyhedron](../compensating-edge-face-pairs.md), including the partition condition.

## Proof depends on

- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md), which identifies the edges whose membership in the silhouette must be tracked.
- [A path of views crossing one facet direction at a time](generic-path-between-admissible-views.md).
- [A single facet-direction crossing swaps silhouette chains](silhouette-swap-across-a-facet-direction.md).
- [Balancing oriented incidences within parallel families](parallel-family-compensation.md).

Fix a parallel class $C$ of facets and take $n$ to be the unit outward normal of one of them. Let $d$ be a unit direction in $n^\perp$ that is not in any other facet-plane direction. Consider the change $\Delta(d)$ in side count from the direction $d-\varepsilon n$ to $d+\varepsilon n$ for sufficiently small positive $\varepsilon$. Normalizing the directions does not affect the count. Here is an oriented form of the upper/lower chain count in §3: with $v(e,f)$ the clockwise unit tangent, a crossing contributes

$$
\Delta(d)=-\sum_{(e,f):\ f\in C}\operatorname{sgn}\bigl(d\cdot(n\times v(e,f))\bigr).
$$

To check the signs, let $g$ be the other facet incident to $e$. The projection of $g$'s outward normal into the plane of $f$ is a positive multiple of the outward in-plane normal to $e$, because the supporting halfspace of $g$ bounds $f$ at $e$. That in-plane normal points along $n_f\times v(e,f)$. If $n_f=n$, the silhouette criterion gives a change of $-\operatorname{sgn}(d\cdot n_g)$ at $e$ as $f$ becomes visible. If $n_f=-n$, visibility changes in the opposite direction, but the in-plane normal also reverses its sign relative to $n\times v(e,f)$. The displayed summand therefore applies on both facets. Adjacent facets are not parallel, so no edge is counted twice here.

If there is a partition into compensating pairs, the two terms in each pair cancel at every crossing. The admissible side count is constant between successive crossings along the path, and hence between any two admissible views. The sets of edges need not stay the same.

Conversely, equiprojectivity makes $\Delta(d)=0$ at every such crossing. For one unoriented edge direction in $C$, choose a unit vector $v_0$ along it. On the circle of directions in $n^\perp$, take $d$ just to either side of $v_0$. The two directions can avoid all the finitely many intersections with other facet-plane directions. Only the terms whose edge is parallel to $v_0$ switch sign. The magnitude of the jump in $\Delta$ is twice the absolute difference between the counts with tangents $v_0$ and $-v_0$. Because both crossing counts vanish, these two counts agree. This holds in each parallel family, giving the required pairing. This sign computation expresses the parallel-family step of the characterization without requiring the projected edges to coincide.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, Theorem 2.1 and §3 (proof sketch).
