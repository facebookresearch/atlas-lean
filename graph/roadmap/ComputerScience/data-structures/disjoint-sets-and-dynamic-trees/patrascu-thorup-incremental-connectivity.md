# Pătraşcu–Thorup: threshold phenomenon for incremental connectivity

Pătraşcu and Thorup proved that incremental connectivity with worst-case edge insertions asymptotically faster than $\lg n / \lg \lg n$ forces query time $n^{1 - o(1)}$, while worst-case union–find gives $O(\lg n / \lg \lg n)$ for both, so slightly faster updates make queries explode.

**Theorem (Pătraşcu–Thorup, 2011).** *Incremental connectivity* on a vertex set of size $n \ge 4$ starts from the graph with no edges and supports $\mathrm{InsertEdge}(s, t)$, which adds the edge $\{s, t\}$ (repeated edges, edges inside a component and loops $s = t$ are allowed and leave the components unchanged when they do not join two components), and $\mathrm{Connected}(s, t)$, which answers whether $s$ and $t$ lie in the same component. In the cell-probe model with cells of $O(\lg n)$ bits, let $t_u$ be the worst-case number of cell probes of an insertion and $t_q$ that of a query, over all operation sequences. If $t_u = o(\lg n / \lg \lg n)$, then $t_q \ge n^{1 - o(1)}$.

Conversely, on a word RAM with $\Theta(\lg n)$-bit words, insertions and queries can both be supported in $O(\lg n / \lg \lg n)$ worst-case time: Blum's union–find structure performs each $\mathrm{Union}$ of two set representatives and each $\mathrm{Find}$ in $O(\lg n / \lg \lg n)$ worst-case time, and one implements $\mathrm{InsertEdge}(s, t)$ by computing $r = \mathrm{Find}(s)$ and $r' = \mathrm{Find}(t)$ and calling $\mathrm{Union}(r, r')$ only if $r \ne r'$, and $\mathrm{Connected}(s, t)$ by comparing $\mathrm{Find}(s)$ with $\mathrm{Find}(t)$. So the threshold $\lg n / \lg \lg n$ for the update time is sharp.

## Expansion

*Lower bound.* Pătraşcu and Thorup choose a hard input distribution and argue about any deterministic structure on it. The hard instance, adapted from Fredman and Saks, randomly builds a forest of $M = n^{1 - \varepsilon}$ trees, each a perfect tree of degree $B = \lg^2 n$, layer by layer through random maps between consecutive layers, inserted in epochs, followed by connectivity queries whose answers depend on these random maps. For two adjacent intervals $I_A, I_B$ of operations, with $W_A$ the set of cells written during $I_A$ and $R_B$ the set of cells read during $I_B$, the structure yields a communication protocol for the problem of answering the queries of $I_B$ given the updates of $I_A$: a zero-error protocol of expected cost $O(\lg(1/p))\,|W_A| + O(w)\,|W_A \cap R_B| + p\,|R_B|$ for every $p \gt 0$, built from a Bloom filter for $W_A$, and a nondeterministic protocol of cost $O(w)\,|W_A \cap R_B| + O(|W_A \cup R_B|)$, built from a retrieval dictionary for the symmetric difference of $W_A$ and $R_B$. Comparing these with communication lower bounds for the induced games forces many queried cells to have been written in each of many epochs; when an insertion makes $o(\lg n / \lg \lg n)$ probes, the cells it writes cannot carry the needed information, and the query cost becomes $n^{1 - o(1)}$.

*Upper bound.* Blum's structure keeps each set as a tree of height $O(\lg n / \lg \lg n)$ whose degree constraints are restored within the same worst-case time bound at each union; a find walks to the root. Edge insertions that do not join two components perform two finds and no union.

Key unstated prerequisites needed before this node is ready for formalization:

- The cell-probe model with worst-case costs, and incremental connectivity with the edge-insertion conventions above.
- The two communication simulations: the Bloom-filter protocol and the nondeterministic retrieval-dictionary protocol for the cells written in one interval and read in the next.
- The Fredman–Saks-style hard distribution of random layered forests and the communication lower bound for the induced game.
- Blum's worst-case union–find with $O(\lg n / \lg \lg n)$ time per operation.

## Depends on

- [The cell-probe model](../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)

## Proof depends on

- [The cell-probe model](../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)
- [Bloom filter](../hashing/bloom-filter/bloom-filter.md)

## Sources

- M. Pătraşcu and M. Thorup, “Don't rush into a union: take time to find your roots”, *Proceedings of the 43rd Annual ACM Symposium on Theory of Computing (STOC 2011)* (2011), 559–568, [doi:10.1145/1993636.1993711](https://doi.org/10.1145/1993636.1993711) (Theorem 1 for the lower bound, and Section 1.1 for the reduction of edge insertion to union–find; the simulation lemmas are Lemmas 3–4 of the author version [https://arxiv.org/abs/1102.1783](https://arxiv.org/abs/1102.1783)).
- N. Blum, “On the Single-Operation Worst-Case Time Complexity of the Disjoint Set Union Problem”, *SIAM Journal on Computing* 15(4) (1986), 1021–1024, [doi:10.1137/0215072](https://doi.org/10.1137/0215072) (worst-case $O(\log n / \log \log n)$ per union and find, used for the upper bound).
