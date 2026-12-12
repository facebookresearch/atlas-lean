# Dynamic planar nearest-neighbor queries

A *dynamic planar nearest-neighbor* data structure maintains a finite set $S$ of points of $\mathbb{R}^2$, the *sites*, under two update operations, *insertion* of a point into $S$ and *deletion* of a point of $S$, and answers *nearest-neighbor queries*: given a point $q \in \mathbb{R}^2$ and $S \ne \emptyset$, return a site $p \in S$ that is nearest to $q$ in Euclidean distance, $\|p - q\| = \min_{s \in S} \|s - q\|$. Throughout, $n$ denotes the current number of sites.

## Related topics

- [Nearest-neighbour queries in logarithmic time](../../voronoi-diagrams/nearest-neighbour-queries-in-logarithmic-time.md): the static problem, for a fixed set of sites.
- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md)

## Sources

- [The Open Problems Project, problem 63](https://topp.openproblem.net/p63), source file `Problems/P.000063` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (a set of $n$ points in the plane subject to insertions, deletions and nearest-neighbor queries, a nearest-neighbor query asking "to find a point among the set that is nearest (in Euclidean distance) to a given a point in the plane").
