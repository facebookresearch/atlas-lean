# Euclidean Voronoi diagram of segments in space

Let the *sites* be a finite set of $n$ closed line segments in $\mathbb{R}^3$. The distance from a point $x$ to a site $s$ is the Euclidean distance to the closed segment, $d(x, s) = \min_{y \in s} \lVert x - y \rVert$; unlike the distance to the line through $s$, it is the distance to the nearer endpoint whenever the orthogonal projection of $x$ onto that line falls outside $s$.

For $x \in \mathbb{R}^3$ let $N(x)$ be the set of sites nearest to $x$, those minimizing $d(x, \cdot)$. The *Voronoi diagram* of the sites partitions $\mathbb{R}^3$ into its *faces*: the connected components of the sets $\{x \in \mathbb{R}^3 : N(x) = T\}$, for nonempty sets $T$ of sites. Its *combinatorial complexity* is the number of its faces of all dimensions: its vertices, edges, two-dimensional faces and connected three-dimensional cells.

Distance to a whole line is a different model, with [its own page](voronoi-diagram-of-lines-in-space.md).

## Related topics

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md): the diagram of point sites in the plane.

## Sources

- [The Open Problems Project, problem 3](https://topp.openproblem.net/p3), source file `Problems/P.000003` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the Voronoi diagram of a set of line segments in three dimensions).
- E. Park and K. Han, "Quadratic Complexity of Voronoi Diagrams in $\mathbb{R}^3$ for Lines from One Ruling of a Regulus", arXiv:2608.27114v3, 2026, <https://arxiv.org/abs/2608.27114v3>: Section 1 (the combinatorial complexity of a three-dimensional Voronoi diagram as the total number of vertices, edges, two-dimensional faces and connected three-dimensional cells), stated there for line sites.
