# The dual of a polygon triangulation is a tree

Let $\mathcal{T}$ be a triangulation of a simple polygon. Its *dual graph* has a node for each triangle and an arc joining two nodes whose triangles share a diagonal. The dual graph is a tree in which every node has degree at most $3$.

## Depends on

- [Diagonals and triangulations of a simple polygon](../part-01/diagonals-and-triangulations-of-a-simple-polygon.md)

## Proof depends on

- [Triangulation theorem for simple polygons](triangulation-theorem-for-simple-polygons.md)

## Sources

- J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987, Chapter 1, <https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/Art_Gallery_Chapter_1.pdf>: Lemma 1.3
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 5, the dual graph of a triangulation is a free tree
