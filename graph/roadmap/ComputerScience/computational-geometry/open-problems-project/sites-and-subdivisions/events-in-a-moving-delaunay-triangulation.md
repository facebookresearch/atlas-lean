# Events in a moving Delaunay triangulation

For a finite set $P(t)$ of at least four planar sites moving in general position, count a *Delaunay event* at a time $t$ of either of the following kinds:

- **Empty-circle event.** Four sites lie on one circle, with no site in its open disk. If the sites occur in cyclic order $p,a,q,b$ and $pq$ is the Delaunay diagonal just before the event, then $ab$ replaces it just after. This edge flip counts once, not once per diagonal.
- **Hull event.** Three sites $a,p,b$, in that order, are collinear on the boundary of the convex hull of $P(t)$. All other sites lie strictly on one side of their line. When $p$ leaves the hull boundary for its interior, the triangle $apb$ appears in the Delaunay triangulation; in the reverse motion it disappears.

The count compares the triangulations immediately before and after each event. A cocircularity with a site strictly inside the disk is not an empty-circle event; continuous movement of vertices with no change of incidence does not count either. The general-position convention excludes simultaneous collinearities and cocircularities.

## Depends on

- [General position for moving planar sites](general-position-for-moving-planar-sites.md)
- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Proof depends on

None.

## Sources

- Natan Rubin, [*On Kinetic Delaunay Triangulations: A Near-Quadratic Bound for Unit Speed Motions*](https://doi.org/10.1145/2746228), *Journal of the ACM* 62(3), article 25 (2015). [Author manuscript, §2, “Delaunay co-circularities”, cases (i) and (ii) and Figure 1; Appendix B](https://arxiv.org/pdf/1312.2194v1).
