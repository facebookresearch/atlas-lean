# Characterizing equiprojectivity by compensating pairs

A full-dimensional convex polytope $P\subset\mathbb R^3$ is equiprojective if and only if its set of edge–face incidences can be partitioned into compensating pairs.

This criterion recognizes equiprojectivity for a given polytope. It does not by itself give a construction of all polytopes with a prescribed number of silhouette sides.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](k-equiprojective-convex-polyhedra.md), with an unspecified common number of sides.
- [Compensating edge–face pairs of a convex polyhedron](compensating-edge-face-pairs.md), including the partition condition.

## Proof depends on

- [Silhouette edges in an admissible view of a convex polyhedron](silhouette-edges-of-convex-polyhedra.md), which identifies the edges whose membership in the silhouette must be tracked.

## Expansion

- Join admissible directions by a path that crosses just one class of parallel facet planes at a time (CCCG §3, Lemma 3.1). Treat opposite parallel facets as one class because their visibility changes together.
- Give the upper- and lower-chain rule for a facet at such a crossing (Lemma 3.2 and Corollary 3.1), and use compensation to show that the number of sides is conserved. Only silhouette membership changes; compensation need not preserve the actual projected edges.
- For the converse, group incidences by parallel edge and facet directions. Show that an uncompensated family produces a crossing at which the number of sides changes; the case analysis in the proof of Theorem 2.1 uses the possible configurations of parallel incidences.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, Theorem 2.1 and §3 (proof sketch).
