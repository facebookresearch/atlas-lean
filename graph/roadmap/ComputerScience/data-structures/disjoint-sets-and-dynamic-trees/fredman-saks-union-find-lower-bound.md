# Fredman–Saks: cell-probe lower bound for union–find

Fredman and Saks proved that every cell-probe data structure for the union–find problem with logarithmic word size needs amortized time of order the inverse Ackermann function per operation, so the Tarjan–van Leeuwen analysis of union by rank with path compression is optimal.

**Theorem (Fredman–Saks, 1989).** Consider the union–find problem on $n \ge 2$ elements, initially in singleton sets, with operations $\mathrm{Union}(A, B)$ merging two current sets and $\mathrm{Find}(x)$ returning a canonical name of the set containing $x$. In the cell-probe model with cells of $b = O(\log n)$ bits, for every data structure and all $m \ge n$ there is a sequence of $n - 1$ unions and $m$ finds on which the data structure performs $\Omega\bigl(m \, \alpha(m, n)\bigr)$ cell probes in total, where $\alpha$ is the inverse Ackermann function used by Tarjan. Hence the amortized cost per operation is $\Omega(\alpha(m, n))$.

## Expansion

The proof uses the chronogram method: operations are grouped into epochs of geometrically decreasing length going back in time, and an information-theoretic argument shows that a random query must read cells written in many different epochs, because the answer depends on information inserted in each epoch and later epochs are too short to overwrite it. For union–find, the epochs are built from a recursive structure of unions mirroring the Ackermann hierarchy, so that the number of epochs a find must touch grows like $\alpha(m, n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- The cell-probe model and amortized cost of dynamic cell-probe structures.
- The inverse Ackermann function and its recursive hierarchy.
- The chronogram (epoch) argument bounding how much information later operations can overwrite.

## Depends on

- [The cell-probe model](../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)
- [Amortized update and query cost of a dynamic cell-probe structure](../amortized-persistent-and-concurrent-structures/dynamic-information-transfer-lower-bounds/amortized-cell-probe-costs.md)

## Proof depends on

- [The cell-probe model](../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)
- [Amortized update and query cost of a dynamic cell-probe structure](../amortized-persistent-and-concurrent-structures/dynamic-information-transfer-lower-bounds/amortized-cell-probe-costs.md)

## Sources

- M. L. Fredman and M. E. Saks, “The cell probe complexity of dynamic data structures”, *Proceedings of the 21st Annual ACM Symposium on Theory of Computing (STOC 1989)* (1989), 345–354, [doi:10.1145/73007.73040](https://doi.org/10.1145/73007.73040) (union–find lower bound, stated in the introduction).
