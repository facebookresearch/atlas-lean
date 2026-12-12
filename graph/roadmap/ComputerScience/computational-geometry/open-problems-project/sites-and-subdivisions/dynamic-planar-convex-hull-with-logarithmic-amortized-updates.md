# Dynamic planar convex hull with logarithmic amortized updates

There is a data structure for a finite set of points of $\mathbb{R}^2$, with $n$ the current number of points, with the following separate bounds:

- insertions and deletions of points take $O(\log n)$ amortized time each;
- [extreme-point, tangent and gift-wrapping queries](queries-on-a-dynamic-planar-convex-hull.md) take $O(\log n)$ worst-case time each.

The bounds for updates are amortized, not worst case, and the result gives no bound for line-stabbing queries (Brodal and Jacob).

## Depends on

- [Queries on a dynamic planar convex hull](queries-on-a-dynamic-planar-convex-hull.md)
- [Amortized cost of an operation](../../../data-structures/amortized-analysis/amortized-cost.md)

## Sources

- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Status/Conjectures (the data structure of Brodal and Jacob, with insertions and deletions in $O(\log n)$ amortized time and extreme-point, tangent and gift-wrapping queries in $O(\log n)$ worst-case time).
- G. S. Brodal and R. Jacob, "Dynamic planar convex hull", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2002), doi:[10.1109/SFCS.2002.1181985](https://doi.org/10.1109/SFCS.2002.1181985); full version arXiv:1902.11169v1, <https://arxiv.org/abs/1902.11169v1>: abstract (insertions and deletions in amortized $O(\log n)$ time; extreme-point, tangent and neighboring-point queries in $O(\log n)$ time).
