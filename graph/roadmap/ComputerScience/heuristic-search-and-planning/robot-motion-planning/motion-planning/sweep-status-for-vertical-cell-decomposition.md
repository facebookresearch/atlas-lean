# Sweep status for vertical cell decomposition

Take a bounded polygonal workspace in which all vertices, including those of the holes, have distinct
$x$-coordinates; in particular no edge is vertical. An **event** is a visit to a vertex. The sweep
visits all vertices from left to right.

For a real number $t$ other than a vertex abscissa, the **status** $L(t)$ lists the original boundary edges
that cross the line $x=t$, in increasing order of the height of the crossing. An edge of the outer polygon
or of a hole with endpoint abscissas $a$ and $b$ belongs to $L(t)$ precisely when $\min(a,b)<t<\max(a,b)$.
The vertical cuts made by the sweep are not part of the status.

At a vertex $(s,h)$ this page distinguishes three lists:

- The incoming status uses the order just to the left of $s$, including edges ending at $s$.
- The wall search uses only edges with $\min(a,b)<s<\max(a,b)$, ordered by height at $s$.
  The candidates are the last crossing strictly below $h$ and the first strictly above $h$, when
  present. Neither incident edge participates in this search.
- The outgoing status includes edges starting at $s$ and uses the order just to the right of $s$.
  In particular, two outgoing edges are compared by their heights there, not by their common height $h$ at $s$.

Here left and right refer to the adjacent open intervals between events, with empty status before the
first event and after the last. Starting and ending refer to increasing $x$, not half-edge orientation.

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

- S. M. LaValle, [*Planning Algorithms*][lavalle2006planning], Cambridge University Press, 2006,
  §6.2.2, pp. 255 and 258–259, Fig. 6.3 for the bounded setting and Figs. 6.6–6.7 for the events and edge order.

[lavalle2006planning]: https://lavalle.pl/planning/ch6.pdf
