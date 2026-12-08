# Minimum-cost convex fair partitions

**Question as posed (TOPP 67).** Fix a convex polygon $P$ in the plane and a positive integer $n$. How can one find a [convex fair partition](../../fair-partitions-of-convex-polygons/is-convex-fair-partition.md) of $P$ into exactly $n$ convex pieces of equal area and equal perimeter that minimizes the total length of the cut segments? How can one find such a partition that minimizes the sum of the pieces' perimeters?

For the cut-length objective, count the union of the shared boundary segments inside $P$, so a cut shared by two pieces is counted once. For the perimeter objective, sum the full perimeters of the pieces.

## Depends on

- [Convex fair partitions](../../fair-partitions-of-convex-polygons/is-convex-fair-partition.md)

## Related questions

TOPP also asked how to decide feasibility for a given $P$ and $n$ if the answer to its universal planar existence question were negative. The [planar existence result](../../fair-partitions-of-convex-polygons/convex-fair-partition-exists-holds.md) addresses that original existence question, not the choice of an optimal partition.

What are the higher-dimensional analogues? For example, what can be said about the corresponding partition and optimization questions for convex polytopes when volume replaces area and boundary surface measure replaces perimeter?

## Sources

- [The Open Problems Project, problem 67, Statement](https://topp.openproblem.net/p67).
