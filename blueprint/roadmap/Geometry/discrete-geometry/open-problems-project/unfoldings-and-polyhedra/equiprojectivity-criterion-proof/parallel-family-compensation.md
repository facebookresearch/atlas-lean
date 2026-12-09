# Balancing oriented incidences within parallel families

For a full-dimensional convex polytope in $\mathbb R^3$, group edge–face incidences by the parallel class of their facet planes and the unoriented parallel class of their edges. In each family, orient each edge by the clockwise traversal of its own facet from outside. A partition of all the incidences into compensating pairs exists exactly when, in every family, the two opposite orientations occur equally often.

## Depends on

- [Compensating edge–face pairs of a convex polyhedron](../compensating-edge-face-pairs.md), including the oriented unit tangent attached to each incidence.
- A family fixes an unoriented line direction for the edge and a plane direction for the facet. Distinct facets with opposite outward normals are allowed in the same family.

## Proof depends on

- Compensation is possible only within a family. Within that family it holds for every pair of incidences with opposite directed tangents, and for no pair with the same directed tangent.
- A complete bipartite graph on two finite sets has a perfect matching exactly when its two sides have equal size.

In a fixed family, its compensation graph is complete bipartite on the two sets of orientations. A compensating partition matches one incidence from each of these sets for every pair. Conversely, if the two sets have equal cardinality, biject them and form a pair for each matched pair of incidences; doing this separately in all the families partitions the whole set. A parallel facet class has at most two facets, and in each convex facet there is at most one edge with a specified directed tangent. Thus the orientation sets each have at most two members. This accounts for the one-vertex, two-isolate, single-edge, three-vertex-path and four-cycle cases of the compensation graph in Figure 4. A choice of one compensating partner for every incidence would not by itself prove the pairs are disjoint; the equal-size condition ensures a genuine matching.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; the authors' CCCG 2003 version, §2 (parallelism and compensation) and §3, Figure 4 and the proof sketch of Theorem 2.1 (compensation graphs in each family).
