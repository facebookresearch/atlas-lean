# The art gallery problem

Here a polygon $P$ is the closed region of the plane bounded by a [simple polygon](../simple-polygons.md) with vertices $v_0, \dots, v_{n-1}$, as a [polygon region](../is-polygon-region.md): $P$ is a compact set with nonempty interior whose frontier is the union of the edges of that simple polygon. The corners of $P$ are the vertices $v_0, \dots, v_{n-1}$. Two points $p, q \in P$ see each other if they are [visible to each other through](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/visibility-from-a-point/visibility-through-an-obstacle-set.md) the complement $\mathbb{R}^2 \setminus P$, that is, if no point outside $P$ lies strictly between them; equivalently, the closed segment $pq$ is contained in $P$. A set $G \subseteq P$ is a guard set of $P$, and its points are called guards, if each point of $P$ sees some point of $G$. A guard set of $P$ is optimal if no guard set of $P$ has fewer points.

The art gallery problem takes as input a polygon $P$ whose corners all have rational coordinates, together with an integer $g$, and asks whether some guard set of $P$ has exactly $g$ points. An instance is written as the list of the corners of $P$ in order along its boundary, each coordinate a fraction of two integers written in binary, followed by $g$ in binary, and its size is its number of bits.

## Depends on

- [Simple polygons](../simple-polygons.md)
- [Is Polygon Region](../is-polygon-region.md)
- [Visibility through an obstacle set](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/visibility-from-a-point/visibility-through-an-obstacle-set.md)

## Proof depends on

None.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: §1.1, p. 4, for visibility, guard sets, optimal guard sets, polygons as Jordan curves made of finitely many segments together with the region they enclose, and the art gallery problem, whose input is a polygon with rational corner coordinates together with an integer $g$; §2, p. 8, where an instance is measured by the number of corners and the bits of their rational coordinates. <https://arxiv.org/abs/1704.06969v4>
