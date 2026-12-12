# Binary space partition of disjoint planar segments

Let $S$ be a set of $n$ pairwise disjoint line segments in the plane. A *binary space partition* (BSP) for $S$ is a recursive decomposition: starting from the whole plane, a step partitions a convex cell along a line, splitting the segments clipped to the cell, and recurses on the parts of the segments in each of the two open half-planes of the line, each with its convex subcell; it stops at cells whose interior meets no segment, so that every segment of $S$ lies on the boundaries of the final cells. The steps form a binary tree, the *BSP tree*, each nonleaf node storing its partition line.

Two parameters of a BSP are counted separately:

- its *size*, the number of *fragments*, the pieces into which the partition lines cut the segments of $S$; since each crossing of a fragment by a partition line increases the number of fragments by one, the size is $n$ plus the number of such crossings;
- its *height*, the height of the BSP tree.

An *auto-partition* is a BSP in which every partition line is the supporting line of a segment of the current subproblem.

## Related topics

- [Trapezoidal map](../../point-location/trapezoidal-map.md): another decomposition of the plane determined by a set of segments.

## Sources

- Cs. D. Tóth, "Binary plane partitions for disjoint line segments", *Discrete & Computational Geometry* 45 (2011), 617–646, doi:[10.1007/s00454-011-9341-0](https://doi.org/10.1007/s00454-011-9341-0); author version at <http://csabatoth.org/bsp16.pdf>: abstract and Section 1 (the recursive decomposition along hyperplanes, recursing on the objects clipped in each of the two open half-spaces; size as the number of resulting fragments; auto-partitions; BSP trees), Section 2 (each cut of a fragment increases the number of fragments by one; cells at the nodes of the BSP tree), and Section 7 (the height of a BSP as the height of the recursion tree).
- J. O'Rourke, "Visibility", Chapter 33 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap33.pdf>: Section 33.8.2 (the open regions of the leaf nodes are empty of points of $S$, and all segments of $S$ lie along the boundaries of the regions).
