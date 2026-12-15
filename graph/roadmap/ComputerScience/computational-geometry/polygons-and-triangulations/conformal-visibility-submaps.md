# Conformal visibility submaps

Let $C$ be a simple nonclosed polygonal curve with $n$ vertices, and consider either its unaugmented horizontal visibility map or an augmented map. A visibility submap is obtained by removing chords; its dual tree is obtained from the visibility tree by contracting the edges corresponding to the removed chords. The boundary of a nonempty submap region alternates unremoved *exit chords* with *arcs*: maximal portions of the double boundary on the region's boundary between consecutive exit chords. An arc may have zero length, but it never contains a chord; in particular, a null-length chord still separates two arcs. Define a region's weight to be zero when it is empty and otherwise the maximum number of non-null-length edges in any one of its arcs; a tree node has the weight of its region.

The submap is *conformal* when every node of its tree has degree at most $4$. For $\gamma \ge 1$, it is *$\gamma$-granular* when (i) every node has weight at most $\gamma$ and (ii) contracting any tree edge incident to at least one node of degree less than $3$ produces a node of weight greater than $\gamma$; by convention, a submap with no exit chord is $\gamma$-granular when (i) holds.

## Depends on

- [Horizontal visibility map of a simple polygonal curve](horizontal-visibility-map-of-a-simple-polygonal-curve.md)

## Sources

- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://www.cs.princeton.edu/~chazelle/pubs/polygon-triang.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524 ([publisher copy](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf)): §§2.2–2.3, pp. 493–496 (submaps, arcs, region and node weights, conformality, and granularity).
