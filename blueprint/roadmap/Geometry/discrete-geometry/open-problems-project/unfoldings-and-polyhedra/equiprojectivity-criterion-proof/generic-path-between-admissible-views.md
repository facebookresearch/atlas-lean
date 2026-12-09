# A path of views crossing one facet direction at a time

For a full-dimensional convex polytope in $\mathbb R^3$, two admissible unit projection directions can be joined by a path on the unit sphere that meets only finitely many facet-plane direction crossings. At each crossing, the direction is parallel to the planes of only one parallel class of facets, and near the crossing the path crosses that plane orthogonally. A class consists of a single facet or a facet and its opposite parallel counterpart.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for admissible orthogonal projection directions.
- The great circle of directions perpendicular to a facet's outward normal. Facets with parallel planes give the same great circle, not two different obstacles.

## Proof depends on

- A path between points off a finite collection of great circles can avoid their pairwise intersection points and meet the circles transversely at finitely many points.
- At a point of a single circle, a sufficiently small segment of the path can use the arc normal to that circle and no other circle.

Use a piecewise smooth path with finitely many transverse crossings and no crossing at a circle intersection. For example, perturb a path made of finitely many great-circle arcs, moving any intermediate endpoints off the given circles and avoiding the finitely many intersections of distinct circles. This leaves only single-circle crossings. Around each crossing use a small neighborhood not meeting any other circle and replace the path locally by one crossing along the normal arc. Between successive crossings, the signs of the dot products with all facet normals stay fixed. This connects view directions; it does not assert that projection sides move continuously through the excluded directions.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; the authors' CCCG 2003 version, §3, Lemma 3.1.
