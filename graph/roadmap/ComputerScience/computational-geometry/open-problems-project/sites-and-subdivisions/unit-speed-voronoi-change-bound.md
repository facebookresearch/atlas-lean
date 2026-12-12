# A near-quadratic bound for unit-speed Voronoi changes

Let $n$ labeled points move in the Euclidean plane, each along a straight line with its own constant velocity of length one. For every fixed $\varepsilon>0$, the maximum number of combinatorial changes of their Voronoi diagram over the entire motion is $O(n^{2+\varepsilon})$. The constant may depend on $\varepsilon$, not on the initial positions or directions. A change concerns the incidences of the labeled cells, not the lengths or positions of their edges.

## Historical question

The Open Problems Project asked: “What is the maximum number of combinatorial changes possible in a Euclidean Voronoi diagram of a set of $n$ points each moving along a line at unit speed in two dimensions?” (Problem 2, “Statement”.) The question places no general-position restriction on the trajectories.

## Proof sketch

Rubin explains in Appendix B, “The General Position Assumption”, that a sufficiently small generic perturbation removes the degeneracies “without decreasing the number of topological changes in the diagram”. An upper bound for the perturbed motions therefore suffices for the original question.

In general position, Rubin counts events in the dual Delaunay triangulation one at a time. For straight unit-speed motions, each quadruple is cocircular at most three times and each triple is collinear at most twice. Under these hypotheses Rubin bounds the empty-circle events; the convex-hull bound accounts for the remaining changes.

## Remarks

The source's claims beyond the statement above.

> Natan Rubin proved an upper bound of $O(n^{2+\epsilon})$, and a quadratic lower bound is known.

— The Open Problems Project, Problem 2, “Status/Conjectures”, 19 September 2017.

## Depends on

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md)

## Proof depends on

- [General position for moving planar sites](general-position-for-moving-planar-sites.md)
- [The Delaunay graph is dual to the Voronoi diagram](../../delaunay-triangulations/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md)
- [Events in a moving Delaunay triangulation](events-in-a-moving-delaunay-triangulation.md)
- [Incidence bounds for straight unit-speed motions](unit-speed-incidence-bounds.md)
- [Counting empty-circle events and hull collinearities](counting-empty-circles-and-hull-collinearities.md)

## Sources

- J. S. B. Mitchell and J. O’Rourke, [*Computational Geometry Column 42*](https://arxiv.org/abs/cs/0108021v1), *International Journal of Computational Geometry & Applications* 11(5), 573–582 (2001), problem 2 (the question and quadratic lower bound).
- [The Open Problems Project, Problem 2: Voronoi Diagram of Moving Points](https://topp.openproblem.net/p2), revision of 19 September 2017, “Statement” and “Status/Conjectures”.
- Natan Rubin, [*On Kinetic Delaunay Triangulations: A Near-Quadratic Bound for Unit Speed Motions*](https://doi.org/10.1145/2746228), *Journal of the ACM* 62(3), article 25 (2015). [Author manuscript, abstract, §§1–2 and Appendices A–B](https://arxiv.org/pdf/1312.2194v1).
