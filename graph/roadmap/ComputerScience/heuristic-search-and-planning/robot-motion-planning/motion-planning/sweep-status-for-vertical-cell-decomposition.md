# Sweep status for vertical cell decomposition

Take a bounded polygonal workspace in which all vertices, including those of the holes, have distinct
$x$-coordinates; in particular no edge is vertical. An **event** is a visit to a vertex. The sweep
visits all vertices from left to right.

For a real number $t$ other than a vertex abscissa, the **status** $L(t)$ lists the original boundary edges
that cross the line $x=t$, in increasing order of the height of the crossing. An edge of the outer polygon
or of a hole with endpoint abscissas $a$ and $b$ belongs to $L(t)$ precisely when $\min(a,b)<t<\max(a,b)$.
The vertical cuts made by the sweep are not part of the status.

By convention here, the status just before or after a visit is read in the adjacent open interval of
abscissas on the corresponding side, not on the line through the vertex itself. The initial and final
lists are empty.

## Depends on

- [Bounded polygonal workspace](../bounded-polygonal-workspaces/workspace.md)
- [All vertices of a polygonal workspace](../bounded-polygonal-workspaces/all-vertices.md)
- [General position of a polygonal workspace](../bounded-polygonal-workspaces/general-position.md)
- [Edges](../../../not-yet-classified/vertical-decomposition-walls/edges.md)
- [Crit X](../trapezoidal-decompositions-of-planar-free-space/crit-x.md)
- [Is Slab](../trapezoidal-decompositions-of-planar-free-space/is-slab.md)
- [Crossing Edges](../trapezoidal-decompositions-of-planar-free-space/crossing-edges.md)
- [Edge Y](../trapezoidal-decompositions-of-planar-free-space/edge-y.md)

## Sources

- S. M. LaValle, [*Planning Algorithms*](https://lavalle.pl/planning/ch6.pdf), Cambridge University Press, 2006,
  §6.2.2, pp. 255 and 258–259, Fig. 6.3 for the bounded setting and Figs. 6.6–6.7 for the events and edge order.
