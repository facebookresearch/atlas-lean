# Plane sweep for vertical cell decomposition

Let $F$ be the interior of a simple polygon with finitely many closed simple polygonal holes removed.
The holes are pairwise disjoint and lie strictly inside the polygon. Let $n$ count all vertices
of the outer polygon and the holes together, with no two at the same $x$-coordinate. In particular no
edge is vertical. This includes a triangle with no holes, for which $n=3$.

Given the polygon boundaries in half-edge records, a plane sweep constructs the vertical decomposition
of $F$ in $O(n\log n)$ time. Its one-dimensional cells are open vertical segments (walls). Its other
cells are the open trapezoids, including triangles, left between the walls and the polygon boundaries.
The output convention here is to make each hit in the interior of a boundary edge a vertex. The
pieces between consecutive vertices replace the original half-edge in its direction, without twins.
Each wall has two opposite half-edges linked as twins. The final faces are exactly the trapezoids.
The successor and predecessor links trace one boundary walk per face. Each face record points to a
half-edge on its walk, and every half-edge on the walk points back to that face. The new vertices are
not free cells.

The time bound concerns construction, not a search for a path. The convention here is to count elementary
coordinate arithmetic, comparisons and individual record accesses at unit cost, not to count bit operations.

The sweep sorts the vertices by increasing $x$ and stores the active original edges in a balanced binary
search tree. Initially the status is empty and each component of $F$ has one face record. At a vertex the sweep
checks which vertical directions enter $F$. For each such direction it takes the nearest crossing among
edges strictly straddling the event abscissa and records a wall to that crossing. This gives two walls,
just the upper or lower wall, or none. The status loses the edges arriving from the left and gains those
leaving to the right: two insertions, two deletions, or one replacement. The tree must maintain logarithmic
height and support neighbour searches, insertions and deletions in $O(\log n)$ time each.

## Depends on

- [Simple polygon](../bounded-polygonal-workspaces/poly.md)
- [Bounded polygonal workspace](../bounded-polygonal-workspaces/workspace.md)
- [Free space of a polygonal workspace](../bounded-polygonal-workspaces/free-space.md)
- [General position of a polygonal workspace](../bounded-polygonal-workspaces/general-position.md)
- [Vertex count of a polygonal workspace](../bounded-polygonal-workspaces/vertex-count.md)
- [Half-edge records for polygonal obstacles](half-edge-records-for-polygonal-obstacles.md)
- [Sweep status for vertical cell decomposition](sweep-status-for-vertical-cell-decomposition.md)
- [Ordered binary trees](../../../data-structures/binary-search-trees-and-balanced-trees/binary-search-tree/ordered.md)
- [Vertex Walls](../../../not-yet-classified/vertical-decomposition-walls/vertex-walls.md)
- [Wall of a trapezoidal decomposition](../trapezoidal-decompositions-of-planar-free-space/vseg.md)
- [Vertical trapezoid](../trapezoidal-decompositions-of-planar-free-space/vtrap.md)
- [Trapezoidal decomposition of a planar set](../trapezoidal-decompositions-of-planar-free-space/trap-decomp.md)
- [Vertical Trap Decomp](../trapezoidal-decompositions-of-planar-free-space/vertical-trap-decomp.md)

## Proof depends on

- [Crossing Edges eq of slab](../trapezoidal-decompositions-of-planar-free-space/crossing-edges-eq-of-slab.md)
- [Edge Y lt of slab](../trapezoidal-decompositions-of-planar-free-space/edge-y-lt-of-slab.md)
- [Top mem open Segment](../../../not-yet-classified/vertical-decomposition-walls/top-mem-open-segment.md)
- [Bot mem open Segment](../../../not-yet-classified/vertical-decomposition-walls/bot-mem-open-segment.md)
- [Length wall List le](../../../not-yet-classified/vertical-decomposition-walls/length-wall-list-le.md)

## Expansion

LaValle sketches the updates. The following are proof obligations for an implementation, not additional
steps attributed to the book.

- Prove that removing the edges ending at the vertex, using the order on the left, leaves the edges
  strictly straddling the event line in height order there. Show that predecessor and successor searches
  at the vertex height give the first hits in the free directions. Insert the edges starting there using
  the order on the right and prove that the resulting tree is ordered and balanced. Bound the initial
  sort by $O(n\log n)$ and the tree work per event by $O(\log n)$, including comparisons and rebalancing,
  without rebuilding the tree when the comparison point moves.
- Account for repeated hits on one edge. With a list of hits per original edge, prove that appending in
  sweep order and reading forward or backward according to orientation produces the split boundary in
  $O(n+w)$ total time, where $w$ is the number of walls. Include the new vertices and their outgoing links.
- Specify the local splices of both wall directions into the boundary walks. Distinguish joining two walks
  of the same face, without creating a face, from splitting a face. Prove that the final walks bound exactly
  the required cells. Bound the splices by constant work per wall and the assignment of face records and
  pointers by $O(n+w)$ in one traversal of the final walks, without relabelling a whole face at each cut.

## Background

For a concrete balance invariant under a fixed key order, see
[Valid AVL tree](../../../data-structures/binary-search-trees-and-balanced-trees/avl-tree/valid.md),
[AVL insertion preserves validity](../../../data-structures/binary-search-trees-and-balanced-trees/avl-tree/valid-insert.md)
and [AVL deletion preserves validity](../../../data-structures/binary-search-trees-and-balanced-trees/avl-tree/valid-erase.md).
For the corresponding bounds, see
[Logarithmic height bound for AVL trees](../../../data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/height-le-log2.md),
[Logarithmic operation count for AVL insertion](../../../data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/time-insert-t-le-log2.md)
and [Logarithmic operation count for AVL deletion](../../../data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/time-delete-t-le-log2.md).
[Logarithmic operation count for AVL search](../../../data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/time-contains-t-le-log2.md)
counts membership tests, not the two neighbour searches above.

For the uniform linear bound on the total number of trapezoids and walls, see
[Vertical Trap Decomp card le](../trapezoidal-decompositions-of-planar-free-space/vertical-trap-decomp-card-le.md)
and [Exists uniform card le](../trapezoidal-decompositions-of-planar-free-space/exists-uniform-card-le.md).
For a supplied decomposition, see [Cell-graph reachability iff path-connectivity](../incidence-graph-connectivity-for-trapezoidal-dec/reachable-iff-joined-in.md).
The reduction for a pair of query points in the whole plane is separate:
[Exists bounded Workspace joined In](../../../not-yet-classified/vertical-query-reduction/exists-bounded-workspace-joined-in.md)
and [Exists workspace reachable iff](../../../not-yet-classified/vertical-query-reduction/exists-workspace-reachable-iff.md).

## Sources

- S. M. LaValle, [*Planning Algorithms*][lavalle2006planning], Cambridge University Press, 2006,
  §6.2.1, pp. 252–253, polygon representation; §6.2.2, pp. 254–255, Figs. 6.2–6.3, cells and general position;
  pp. 257–259, sweep, balanced-tree operations and construction time.

[lavalle2006planning]: https://lavalle.pl/planning/ch6.pdf
