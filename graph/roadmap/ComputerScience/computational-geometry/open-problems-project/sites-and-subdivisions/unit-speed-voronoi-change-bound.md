# A near-quadratic bound for unit-speed Voronoi changes

Let $n$ labeled points move in the Euclidean plane, each along a straight line with its own constant velocity of length one. Count changes in Rubin’s general-position model: events are crossings and no two occur at the same time. For every fixed $\varepsilon>0$, the maximum number of combinatorial changes of the Voronoi diagram over the entire motion is $O(n^{2+\varepsilon})$. The constant may depend on $\varepsilon$, not on the initial positions or directions. A change concerns the incidences of the labeled cells, not the lengths or positions of their edges.

## Historical question

The Open Problems Project asked for the worst-case number of such changes as a function of $n$. Its September 2017 revision records Rubin's upper bound as settling the conjectured *near*-quadratic growth and reports the known $\Omega(n^2)$ lower bound. It does not assert that $O(n^2)$ is an upper bound.

## Proof sketch

Rubin counts events in the dual Delaunay triangulation, using general position to separate event times. Unit-speed straight trajectories satisfy the limits of three cocircularities per quadruple and two collinearities per triple. Under these hypotheses Rubin bounds the empty-circle events; the convex-hull bound accounts for the remaining changes. Thus hull changes are included, not just diagonal flips.

## Depends on

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md)
- [General position for moving planar sites](general-position-for-moving-planar-sites.md)

## Proof depends on

- [The Delaunay graph is dual to the Voronoi diagram](../../delaunay-triangulations/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md)
- [Events in a moving Delaunay triangulation](events-in-a-moving-delaunay-triangulation.md)
- [Incidence bounds for straight unit-speed motions](unit-speed-incidence-bounds.md)
- [Counting empty-circle events and hull collinearities](counting-empty-circles-and-hull-collinearities.md)

## Sources

- J. S. B. Mitchell and J. O’Rourke, [*Computational Geometry Column 42*](https://arxiv.org/abs/cs/0108021v1), *International Journal of Computational Geometry & Applications* 11(5), 573–582 (2001), problem 2 (the question and quadratic lower bound).
- [The Open Problems Project, Problem 2: Voronoi Diagram of Moving Points](https://topp.openproblem.net/p2), revision of 19 September 2017, “Statement” and “Status/Conjectures”.
- Natan Rubin, [*On Kinetic Delaunay Triangulations: A Near-Quadratic Bound for Unit Speed Motions*](https://doi.org/10.1145/2746228), *Journal of the ACM* 62(3), article 25 (2015). [Author manuscript, abstract, §§1–2 and Appendices A–B](https://arxiv.org/pdf/1312.2194v1).
