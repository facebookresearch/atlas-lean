# A single facet-direction crossing swaps silhouette chains

Let $P$ be a full-dimensional convex polytope in $\mathbb R^3$. Suppose $d$ is parallel to the plane of a facet $f$ and to no other facet plane except that of its opposite parallel counterpart, if it has one. Perturb $d$ to the two sides of that plane, sufficiently slightly in its normal direction. The silhouette edges belonging to $f$ are its upper boundary chain for $d$ on the side where $f$ is invisible, and its lower chain on the side where $f$ is visible. The upper chain consists of the edges visible in the plane of $f$ from direction $d$; the lower chain is the complementary set of edges. If there is an opposite parallel facet, it undergoes the opposite visibility change in the same perturbation. The two chains there switch in the reverse order. All edges not incident to either changing facet retain their silhouette membership.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for the projection and its admissible directions.
- Outward facet normals and visibility: a facet is visible from a view direction when their dot product is positive.

## Proof depends on

- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md), which selects exactly the edges between facets of opposite visibility.
- At an edge of $f$, the outward normal of the other incident facet, projected into the plane of $f$, points outward perpendicular to that edge.

## Expansion

A good expansion states the upper and lower chains of each changing facet and records their order on both sides of the crossing, following Hasan and Lubiw, Lemma 3.2, Corollary 3.1 and Figure 3.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; the authors' CCCG 2003 version, §3, Lemma 3.2, Corollary 3.1 and Figure 3.
