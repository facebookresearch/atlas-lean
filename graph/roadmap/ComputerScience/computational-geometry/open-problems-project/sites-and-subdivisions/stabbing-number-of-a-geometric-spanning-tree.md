# Stabbing number of a geometric spanning tree

Let $L$ be a finite set of closed line segments in the plane. The *stabbing number* of a line $\ell$ with respect to $L$ is the number of segments of $L$ that $\ell$ intersects. A segment counts as soon as $\ell$ meets it, in its interior or at an endpoint. In particular, a line through a point counts every segment having that point as an endpoint, and a line containing a segment counts that segment.

- The *stabbing number* of $L$ is the maximum of the stabbing numbers of all lines $\ell$.
- The *axis-parallel stabbing number* of $L$ is the maximum over horizontal and vertical lines only.

Let $P$ be a finite set of points in the plane. A *spanning tree* of $P$ is a [spanning tree](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/is-spanning-tree-in.md) of the complete graph on $P$, each edge drawn as the segment joining its two endpoints; edges may cross. The stabbing numbers of a spanning tree are those of its set of edge segments, and

- $\operatorname{St\text{-}Tre}(P)$ is the minimum stabbing number of a spanning tree of $P$;
- $\operatorname{St\text{-}Tre}_2(P)$ is the minimum axis-parallel stabbing number of a spanning tree of $P$.

The two minima are taken over different families of lines and define different optimization problems.

## Depends on

- [Spanning tree within an edge set](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/is-spanning-tree-in.md)

## Sources

- S. P. Fekete, M. E. Lübbecke and H. Meijer, "Minimizing the stabbing number of matchings, trees, and triangulations", *Discrete & Computational Geometry* 40 (2008), 595–621, doi:[10.1007/s00454-008-9114-6](https://doi.org/10.1007/s00454-008-9114-6); author version arXiv:cs/0310034v3, <https://arxiv.org/abs/cs/0310034v3>, whose numbering is used here: Section 1 (the stabbing number of a set of segments, "the maximum number of segments that are encountered (in their interior or at an endpoint) by any line", and the axis-parallel stabbing number) and Section 2 (the stabbing number of a line as the number of segments it intersects, the stabbing number and axis-parallel stabbing number of a set of segments, and the notation $\operatorname{St\text{-}Tre}(P)$ and $\operatorname{St\text{-}Tre}_2(P)$).
- [The Open Problems Project, problem 20](https://topp.openproblem.net/p20), source file `Problems/P.000020` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("The stabbing number of a tree $T$ is the maximum number of edges of $T$ intersected by a line").
