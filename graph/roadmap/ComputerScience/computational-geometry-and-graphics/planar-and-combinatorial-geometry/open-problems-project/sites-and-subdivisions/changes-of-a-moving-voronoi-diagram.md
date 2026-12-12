# Changes of a moving Voronoi diagram

**Question as posed (TOPP 2).** Take $n$ points in the plane, each moving at constant unit speed along its own straight line, with directions chosen freely. Over all time, as a function of $n$, what is the worst-case number of discrete changes in the combinatorial structure of their Euclidean Voronoi diagram?

**Published result.** Rubin proved a near-quadratic upper bound for the corresponding kinetic Delaunay changes for straight unit-speed trajectories: for each fixed positive $\varepsilon$, the bound is $O(n^{2+\varepsilon})$.

Related Atlas material: [The Delaunay graph is dual to the Voronoi diagram](../../../proximity-and-geometric-algorithms/delaunay-triangulations/part-02/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md).

## Depends on

- [Voronoi diagram of a planar point set](../../../proximity-and-geometric-algorithms/voronoi-diagrams/part-02/voronoi-diagram.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Define the events being counted, including how simultaneous cocircularities are treated; a change of distances without a change of cell adjacencies is not an event.

## Sources

- [The Open Problems Project, problem 2](https://topp.openproblem.net/p2).
- [On Kinetic Delaunay Triangulations](https://doi.org/10.1145/2746228).
