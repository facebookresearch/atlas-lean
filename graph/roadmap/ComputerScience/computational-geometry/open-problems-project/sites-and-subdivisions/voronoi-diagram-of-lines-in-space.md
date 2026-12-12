# Euclidean Voronoi diagram of lines in space

Let the *sites* be a finite set of $n$ lines in $\mathbb{R}^3$. The distance from a point $x$ to a site $\ell$ is the Euclidean distance to the whole line, $d(x, \ell) = \min_{y \in \ell} \lVert x - y \rVert$.

For $x \in \mathbb{R}^3$ let $N(x)$ be the set of sites nearest to $x$, those minimizing $d(x, \cdot)$. The *Voronoi diagram* of the sites partitions $\mathbb{R}^3$ into its *faces*: the connected components of the sets $\{x \in \mathbb{R}^3 : N(x) = T\}$, for nonempty sets $T$ of sites. Its *combinatorial complexity* is the number of its faces of all dimensions: its vertices, edges, two-dimensional faces and connected three-dimensional cells.

Distance to a closed segment is a different model, with [its own page](voronoi-diagram-of-segments-in-space.md).

## Related topics

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md): the diagram of point sites in the plane.

## Sources

- E. Park and K. Han, "Quadratic Complexity of Voronoi Diagrams in $\mathbb{R}^3$ for Lines from One Ruling of a Regulus", arXiv:2608.27114v3, 2026, <https://arxiv.org/abs/2608.27114v3>: Section 1 (each line a site, the Euclidean distance $d(x, \ell)$ from a point to a site, the nearest Voronoi diagram partitioning space by the sites minimizing it, and its combinatorial complexity, "the total number of vertices, edges, two-dimensional faces, and connected three-dimensional cells").
- [The Open Problems Project, problem 3](https://topp.openproblem.net/p3), source file `Problems/P.000003` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the Voronoi diagram of a set of lines in three dimensions).
