# Updates and queries on a planar convex hull

**Question as posed (TOPP 12).** Is there a data structure for a planar point set under insertions and deletions where every operation takes $O(\log n)$ time, with $n$ the current size? The operations are the updates plus four hull queries: the hull vertex extreme in a given direction; whether a query point is inside the hull, and if not, the two tangents from it; the two hull neighbors of a given hull vertex; and the hull edges, if any, crossed by a query line.

**Published result.** Brodal and Jacob give logarithmic amortized insertion and deletion and logarithmic worst-case extreme-point, tangent and neighbor queries. These guarantees do not assert that all four query types and both updates take worst-case logarithmic time.

Related Atlas material: [Tangents from an external point to a convex polygon](../../convex-hull-algorithms/part-04/tangents-from-an-external-point-to-a-convex-polygon.md).

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/part-01/convex-hull-of-a-finite-planar-point-set.md)
- [Amortized cost of an operation](../../../../data-structures/amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Keep separate bounds for updates, directional extrema, tangents, hull neighbors and line stabbing. A yes/no intersection test need not locate the hit edges.

## Sources

- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12).
- [Dynamic planar convex hull](https://doi.org/10.1109/SFCS.2002.1181985).
