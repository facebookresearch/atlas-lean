# Compensating edge–face pairs of a convex polyhedron

For a full-dimensional convex polytope $P\subset\mathbb R^3$, an **edge–face incidence** is a pair $(e,f)$ in which $f$ is a facet and $e$ is an edge of $f$. Orient each incidence along its edge in the clockwise traversal of the boundary of its own facet, viewed from outside $P$. Let $v(e,f)$ be its oriented unit tangent in $\mathbb R^3$.

Two distinct incidences $(e,f)$ and $(e',f')$ **compensate** if their edges are parallel, their facets are the same or have parallel planes, and $v(e,f)=-v(e',f')$. Parallel edges alone are not enough. Incidences with the same edge but different adjacent facets are distinct incidences, not a single object to be counted once.

A partition into compensating pairs is a partition of the set of **incidences** into two-element blocks satisfying this relation; every incidence belongs to exactly one block.

## Expansion

Statement prerequisites:

- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md), for the edges and facets and the facet polygons whose boundaries are oriented.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, §2, definition of edge–face duples, parallelism and compensation.
