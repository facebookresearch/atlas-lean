# Half-edge records for polygonal obstacles

Suppose the boundary between free and blocked regions in the plane consists of a finite family of disjoint
simple polygonal cycles. In LaValle's representation each cycle runs with the blocked side on the left:

- A vertex refers to its point in the plane and to one outgoing half-edge.
- A face refers to one half-edge of its enclosing cycle, or to none for the unbounded face. It also lists one
  half-edge per hole, with an empty list if there are no holes.
- A half-edge refers to its starting vertex, its face, its predecessor and successor around that face's boundary
  cycle, and optionally its twin. An obstacle boundary edge has no twin. A cut through free space has two
  half-edges, directed oppositely and referring to each other as twins.

This differs from a [Doubly-connected edge list](../../../computational-geometry/line-segment-intersection-reporting/doubly-connected-edge-list.md),
where every edge has two twin half-edges and the regions on both sides are faces.

## Depends on

- [Simple polygon](../bounded-polygonal-workspaces/poly.md)
- [Cyclic edge list of a polygon](../bounded-polygonal-workspaces/cyclic-edges.md)

## Sources

- S. M. LaValle, [*Planning Algorithms*][lavalle2006planning], Cambridge University Press, 2006,
  §6.2.1, pp. 252–253, Fig. 6.1 and the three record types; §6.2.2, p. 258, insertion of vertical cuts.

[lavalle2006planning]: https://lavalle.pl/planning/ch6.pdf
