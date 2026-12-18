# Plane sweep for vertical cell decomposition

Let $F$ be the interior of a simple polygon with finitely many closed simple polygonal holes removed.
The holes are pairwise disjoint and lie strictly inside the polygon. Let $n$ count all vertices
of the outer polygon and the holes together, with no two at the same $x$-coordinate. In particular no
edge is vertical. This includes a triangle with no holes, for which $n=3$.

Given the polygon boundaries in half-edge records, a plane sweep constructs the vertical decomposition
of $F$ in $O(n\log n)$ time. Its one-dimensional cells are open vertical segments (walls). Its other
cells are the open trapezoids, including triangles, left between the walls and the polygon boundaries.
The output is the half-edge records of $F$ with each wall added as a pair of twin half-edges, and the
faces of these records are exactly the trapezoids.
The time bound concerns construction, not a search for a path. The convention here is to count elementary
coordinate arithmetic, comparisons and individual record accesses at unit cost, not to count bit operations.

The sweep sorts the vertices by increasing $x$ and stores the sweep status in a balanced binary search tree.
Initially the status is empty and each component of $F$ has one face record. At a vertex, the sweep checks
which of the two vertical directions lead into $F$. In each such direction it locates the first boundary
edge hit and records the intervening wall with two twin half-edges. This gives two walls, just the upper or
just the lower wall, or none. The status loses each incident edge coming from the left and gains each one
leaving to the right: two insertions, two deletions, or one replacement.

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

## Expansion

LaValle gives the event cases and the time bound but sketches the data structure updates. A full analysis needs:

- A specification of the status searches at a vertex, excluding its incident edges, and a proof that the
  updates preserve the order and find precisely the maximal free extensions.
- A representation of the changing boundary cycles and a proof that inserting the walls produces exactly the
  required cells. Account for cuts joining different cycles of one face as well as cuts splitting a face.
- A cost analysis covering the initial sort, the logarithmic search and update costs in the balanced tree,
  and all changes to the half-edge and face records over the $n$ events.

## Background

For the uniform linear bound on the total number of trapezoids and walls, see
[Vertical Trap Decomp card le](../trapezoidal-decompositions-of-planar-free-space/vertical-trap-decomp-card-le.md)
and [Exists uniform card le](../trapezoidal-decompositions-of-planar-free-space/exists-uniform-card-le.md).
For a supplied decomposition, see [Cell-graph reachability iff path-connectivity](../incidence-graph-connectivity-for-trapezoidal-dec/reachable-iff-joined-in.md).
The reduction for a pair of query points in the whole plane is separate:
[Exists bounded Workspace joined In](../../../not-yet-classified/vertical-query-reduction/exists-bounded-workspace-joined-in.md)
and [Exists workspace reachable iff](../../../not-yet-classified/vertical-query-reduction/exists-workspace-reachable-iff.md).

## Sources

- S. M. LaValle, [*Planning Algorithms*](https://lavalle.pl/planning/ch6.pdf), Cambridge University Press, 2006,
  §6.2.1, pp. 252–253, polygon representation; §6.2.2, pp. 254–255, Figs. 6.2–6.3, cells and general position;
  pp. 257–259, sweep, event updates and construction time.
