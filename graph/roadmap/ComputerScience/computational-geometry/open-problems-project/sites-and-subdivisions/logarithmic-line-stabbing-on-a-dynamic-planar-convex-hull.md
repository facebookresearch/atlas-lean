# Logarithmic line-stabbing on a dynamic planar convex hull

Is there a data structure for a finite set of points of $\mathbb{R}^2$, with $n$ the current number of points, in which insertions and deletions of points and [line-stabbing queries](queries-on-a-dynamic-planar-convex-hull.md) each take $O(\log n)$ amortized time? The same question with $O(\log n)$ worst-case bounds for each of these operations is stronger.

A line-stabbing query must return the edges of the hull that the line intersects. Deciding only whether the line meets the hull takes two extreme-point queries, which [the Brodal–Jacob structure](dynamic-planar-convex-hull-with-logarithmic-amortized-updates.md) supports in logarithmic time; that structure gives no bound for line-stabbing queries.

## Depends on

- [Queries on a dynamic planar convex hull](queries-on-a-dynamic-planar-convex-hull.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks for insertions, deletions and "various queries about the convex hull of the current set of $n$ points, all in $O(\log n)$ time per operation", the line-stabbing query among them (Statement). After Brodal and Jacob, it remains open "whether logarithmic bounds can be achieved (amortized or worst case) for line-stabbing queries" (Status/Conjectures). Overmars and van Leeuwen's paper "describes a data structure supporting insertions and deletions in $O(\log^2 n)$ worst-case time and all types of queries described above in $O(\log n)$ worst-case time" (Partial and Related Results).

## Sources

- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- M. H. Overmars and J. van Leeuwen, "Maintenance of configurations in the plane", *Journal of Computer and System Sciences* 23 (1981), 166–204.
