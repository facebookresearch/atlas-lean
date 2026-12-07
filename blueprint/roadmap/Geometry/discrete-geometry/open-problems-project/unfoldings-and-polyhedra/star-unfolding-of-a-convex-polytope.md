# Star unfolding of a convex polytope

Let $P$ be a finite, full-dimensional convex polytope in $\mathbb{R}^3$. There is a suitable source point on its boundary such that cutting along the intrinsic shortest paths from that point to the vertices gives a one-piece, nonoverlapping planar development of the whole boundary. These paths may cross face interiors. This is the star unfolding.

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the convex body whose boundary is cut.
- [Full-dimensional convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-full-dim.md): the ambient dimension is $3$ and so is the affine dimension of $P$.
- [General unfoldings of polyhedral surfaces](general-unfoldings-of-polyhedral-surfaces.md): the cut surface and the required planar development.

## Proof depends on

The missing prerequisites are a common-source lemma giving shortest paths to all vertices whose union is a cut tree, a development lemma for the one piece obtained by cutting along that tree, and a global nonoverlap lemma for that development. Existence of a shortest path to each vertex separately does not establish these properties.

## Sources

- Erik D. Demaine and Joseph O’Rourke, [*A Survey of Folding and Unfolding in Computational Geometry*](https://library.slmath.org/books/Book52/files/12dem.pdf), in *Combinatorial and Computational Geometry*, MSRI Publications 52, Cambridge University Press, 2005, pp. 167–211, §4.1, printed p. 194 (star construction and nonoverlap).
