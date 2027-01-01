# Alstrup–Husfeldt–Rauhe: the marked ancestor lower bound

Alstrup, Husfeldt and Rauhe proved a cell-probe tradeoff for the marked ancestor problem on suitable complete trees of large degree, $t_q = \Omega(\log n/\log(t_u \log n))$, with a matching word-RAM upper bound at polylogarithmic update time, and derived lower bounds for many dynamic problems by reductions.

**Theorem (Alstrup–Husfeldt–Rauhe, 1998).** In the *marked ancestor problem* a rooted tree $T$ is fixed; every node is marked or unmarked (initially all unmarked), the updates are $\mathrm{mark}(v)$ and $\mathrm{unmark}(v)$, and the query $\mathrm{firstmarked}(v)$ returns the nearest marked node on the path from $v$ to the root, if any; in the *existential* version the query only answers whether such a node exists. Work in the cell-probe model with cells of $\Theta(\log n)$ bits, and let $t_u \ge 1$ and $t_q$ be the worst-case numbers of probes of an update and a query. Then for all sufficiently large $n$ and every $t_u$ there is a complete rooted tree with at most $n$ leaves, of degree chosen depending on $n$ and $t_u$ (polynomial in $t_u \log n$), such that every data structure for the existential marked ancestor problem on this tree with worst-case update cost at most $t_u$ has

$$
t_q = \Omega\Bigl(\frac{\log n}{\log(t_u \log n)}\Bigr).
$$

The bound therefore also holds for $\mathrm{firstmarked}$. In particular, worst-case update time $t_u = (\log n)^{O(1)}$ forces $t_q = \Omega(\log n / \log \log n)$; conversely, on a unit-cost word RAM with $\Theta(\log n)$-bit words, the source gives a structure supporting $\mathrm{mark}$, $\mathrm{unmark}$ and $\mathrm{firstmarked}$ on any rooted tree with $n$ nodes in $O(\log n / \log \log n)$ worst-case time per operation, so the lower bound is tight at this point of the tradeoff.

## Expansion

When $\log n/\log(t_u\log n)$ is bounded, a nonconstant query already gives the constant lower bound. Otherwise take an integral degree $b$ polynomial in $t_u\log n$ and height $\lfloor\log_b n\rfloor$. This uses at most $n$ leaves (pad outside the hard subtree if needed) and supplies $\Theta(\log n/\log(t_u\log n))$ levels for the chronogram argument. Updates are grouped into epochs of geometrically growing size going back in time, epoch $i$ marking random nodes at level $i$, and the answer to a random existential query on a leaf depends on whether the marked nodes of each epoch include an ancestor of that leaf. An encoding argument shows that the cells written in each epoch must be probed with constant probability by a random query, because the later, shorter epochs write too few cells (at most $t_u$ times their length) to store the information about the earlier marks; summing over epochs gives the stated query bound. The source derives lower bounds for further problems (dynamic range searching, interval maintenance, ray shooting, static tree union–find and others) by reductions from the marked ancestor problem; each of those consequences holds with the parameters and domain of its own reduction and is not part of the statement above.

Key unstated prerequisites needed before this node is ready for formalization:

- The cell-probe model with worst-case update and query costs.
- The marked ancestor problem and its existential version on a fixed rooted tree.
- The chronogram (epoch) method and the encoding argument on complete trees of degree polynomial in $t_u \log n$.
- The word-RAM upper-bound structure with $O(\log n / \log \log n)$ worst-case time per operation.

## Depends on

- [The cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)

## Proof depends on

- [The cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)

## Sources

- S. Alstrup, T. Husfeldt and T. Rauhe, “Marked ancestor problems”, *Proceedings of the 39th Annual Symposium on Foundations of Computer Science (FOCS 1998)* (1998), 534–543, [doi:10.1109/sfcs.1998.743504](https://doi.org/10.1109/sfcs.1998.743504) (main theorem, stated in Section 1).
