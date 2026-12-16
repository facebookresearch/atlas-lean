# Guibas–Stolfi divide-and-conquer Delaunay triangulation

For n points in the plane with no four on a circle, the Delaunay triangulation, and with it the Voronoi diagram, can be computed in O(n log n) time by splitting the points at the median of their lexicographic order and merging the two Delaunay triangulations in linear time.

**Theorem (Guibas and Stolfi, 1985).** Running times are in the real RAM model (exact arithmetic $+, -, \times, \div$ and comparisons of real numbers at unit cost). Let $P \subset \mathbb{R}^2$ be a set of $n \ge 3$ distinct points, not all on one line, no four of which lie on a common circle, so that $P$ has a unique Delaunay triangulation $DT(P)$. There is a deterministic algorithm that computes $DT(P)$ in $O(n \log n)$ time, represented in the quad-edge data structure, which encodes a planar subdivision and its dual simultaneously; the Voronoi diagram of $P$ is then obtained in $O(n)$ further time. The algorithm sorts $P$ lexicographically (by $x$-coordinate, ties broken by $y$-coordinate), splits the sorted sequence into a left part $L$ and a right part $R$ of sizes $\lfloor n/2 \rfloor$ and $\lceil n/2 \rceil$, computes the Delaunay subdivisions of $L$ and $R$ recursively (sets of two or three points, possibly collinear, are handled directly), and merges them into $DT(P)$ in $O(|P|)$ time.

The cocircularity assumption is what makes the duality exact: then every Voronoi vertex has degree three and the Delaunay edges are exactly the duals of the Voronoi edges. With four cocircular points the Delaunay subdivision has a non-triangular face, and any triangulation of it contains a diagonal with no dual Voronoi edge. Collinear triples are allowed; subproblems may be collinear, in which case their Delaunay subdivision is a path.

## Expansion

The lexicographic split makes $\operatorname{conv}(L)$ and $\operatorname{conv}(R)$ disjoint and separated by a line. Every edge of $DT(P)$ joining two points of $L$ is an edge of the Delaunay subdivision of $L$, since an empty circle for $P$ is empty for $L$, and likewise for $R$; so the merge only deletes edges of the two halves and adds cross edges. The lower common tangent of the two hulls is a Delaunay cross edge. From the current cross edge $lr$ the merge examines the next candidate neighbours of $l$ in the left subdivision and of $r$ in the right one, in angular order; a left candidate whose successor lies inside the circumcircle of $l$, $r$ and the candidate is deleted together with its edge to $l$, and similarly on the right. Of the two surviving candidates, the in-circle test selects the one whose circle through $l$ and $r$ is empty, and the corresponding cross edge is added; the process stops at the upper common tangent.

Each step either deletes an edge, which never returns, or adds a cross edge, and a planar subdivision on $n$ points has $O(n)$ edges, so the merge takes $O(n)$ time; with the presorting, the recurrence $T(n) = 2T(n/2) + O(n)$ gives $O(n \log n)$. The quad-edge structure supports the needed updates with the primitives MakeEdge and Splice (and the derived Connect and DeleteEdge) in constant time each.

Key unstated prerequisites needed before this node is ready for formalization:

- The empty-circle characterization of Delaunay edges and uniqueness of the Delaunay triangulation without four cocircular points
- The in-circle predicate as an orientation test of lifted points
- Common tangents of two convex polygons separated by a line
- The quad-edge representation of a subdivision and its dual, with the primitives MakeEdge and Splice

## Depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Existence and uniqueness of the Delaunay triangulation](../../delaunay-triangulations/existence-and-uniqueness-of-the-delaunay-triangulation.md)
- [The Delaunay graph is dual to the Voronoi diagram](../../delaunay-triangulations/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md)

## Proof depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Existence and uniqueness of the Delaunay triangulation](../../delaunay-triangulations/existence-and-uniqueness-of-the-delaunay-triangulation.md)
- [The Delaunay graph is dual to the Voronoi diagram](../../delaunay-triangulations/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md)
- [Empty circle characterization of Delaunay edges](../../delaunay-triangulations/empty-circle-characterization-of-delaunay-edges.md)
- [The in-circle test as a lifted orientation test](../../delaunay-triangulations/the-in-circle-test-as-a-lifted-orientation-test.md)

## Sources

- L. J. Guibas and J. Stolfi, "Primitives for the manipulation of general subdivisions and the computation of Voronoi diagrams", *ACM Transactions on Graphics* 4(2) (1985), 74–123, [https://doi.org/10.1145/282918.282923](https://doi.org/10.1145/282918.282923) (the divide-and-conquer Delaunay algorithm and its analysis, and the quad-edge structure).
