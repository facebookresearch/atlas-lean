# A crossing family puts an endpoint in each unbounded region

Let $p\geq1$ segments with endpoints in a finite plane point set in general position be pairwise properly crossing. There are $p$ pairwise nonparallel lines such that each open unbounded region of their arrangement contains exactly one of the $2p$ endpoints of these segments. The regions are the connected components of the complement of the lines that are unbounded. Other sites need not be in those regions.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for the pairwise proper crossing and general-position conventions.
- The open regions and half-planes of a finite line arrangement.

## Proof depends on

- Rotate each supporting line counterclockwise through the same sufficiently small positive angle about its segment's midpoint. Distinct supporting lines are nonparallel, and rotating their directions by the same angle preserves this. Strict separation of the endpoints of a different segment by a supporting line persists under the rotation. Each segment is also cut at its midpoint by its own rotated line. Thus both endpoints of each segment lie in open regions, and the ray extending the segment outwards from either endpoint stays on the same side of every line. Those endpoint regions are unbounded.
- The endpoint regions are all distinct. For two segments, orient their directions $d_i,d_j$ so that the determinant of $(d_i,d_j)$ is positive. With sides signed by the determinant with the corresponding directed line as first argument, the positive endpoint of the first segment has signs $(-,-)$ against the two rotated lines, and the positive endpoint of the second has signs $(+,-)$. The own-line sign comes from the common counterclockwise rotation; the other signs are the unchanged strict signs from the original proper crossing. The negative endpoints have the opposite signs. This distinguishes all four endpoints using just those two lines. Endpoints of the same segment are also distinguished when $p=1$.
- A sufficiently large circle surrounds every line intersection and every bounded region. Each unbounded region meets it: choose the circle to enclose a point in each such region, and use a segment in the region from that point to a point outside the circle. The $2p$ intersections with the lines cut the circle into $2p$ open arcs, each in one region. There are at most $2p$ unbounded regions, so the distinct endpoint regions account for all of them.

## Sources

- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125. The arrangement step of Lemma 14 ([author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), p. 13); see the use of a large circle in Theorem 9, p. 11.
