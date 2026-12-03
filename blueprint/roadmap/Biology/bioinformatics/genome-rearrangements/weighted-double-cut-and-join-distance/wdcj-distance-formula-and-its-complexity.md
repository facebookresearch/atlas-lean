# wDCJ distance formula and its complexity

Let $g_1 = (G, w_1)$ and $g_2 = (H, w_2)$ be weighted genomes on the $2N$ extremities of $N$ genes, perfect matchings whose edges (intergenes) carry natural-number weights (intergene sizes), and let them be evenly weighted, $\sum_e w_1(e) = \sum_e w_2(e)$. Write $c$ for the number of cycles of their breakpoint graph $G \sqcup H$, $n_b$ for the number of balanced cycles (of imbalance $w_1(C) - w_2(C) = 0$) and $n_u$ for the number of unbalanced ones, and $m = n_u - p$, where $p$ is the largest number of parts of a partition of the unbalanced cycles into parts of total imbalance $0$. A natural number $d$ is the *wDCJ distance* when at most $d$ wDCJs transform $g_1$ into $g_2$ and no fewer do. Assume the [double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md): for genomes $A$, $B$ on the same genes there is $d$ with $2d = 2N - 2C - I$ ($C$ cycles and $I$ odd paths of their adjacency graph) such that at most $d$ DCJs transform $A$ into $B$ and no fewer do; write $d_{DCJ}(G, H)$ for this $d$. Then:

1. if every cycle of $G \sqcup H$ is balanced, $d_{DCJ}(G, H)$ is the wDCJ distance, and $d_{DCJ}(G, H) = N - c = N - n_b$;
2. the wDCJ distance is $N - c + 2m$.

For inputs given as pairs of weighted adjacency lists, well formed when both lists describe weighted genomes and these are evenly weighted:

3. the decision problem of the instances $(x, K)$ with $x$ well formed and at most $K$ wDCJs transforming its first weighted genome into its second is NP-complete (in NP and NP-hard under polynomial-time many-one reductions), both with its numbers in binary and with its intergene sizes and $K$ in unary, so it is strongly NP-complete;
4. there is a polynomial-time computable $A$ such that for every well-formed input $x$, at most $A(x)$ wDCJs transform the first weighted genome into the second, and $3 A(x) \le 4k$ for every $k$ such that at most $k$ wDCJs do: $A$ approximates the wDCJ distance within a factor $4/3$;
5. the wDCJ distance is computed in fixed-parameter time in $n_u$: some $R$ computable in FPT time, applied to the encoding of a well-formed input and to its number $n_u$ of unbalanced cycles, gives their wDCJ distance; and some polynomial-time computable $A$, applied to the encoding of a well-formed input and to a list of $3^{n_u}$ entries, gives their wDCJ distance.

## Remarks

Fertin, Jean and Tannier (Statement of the problem, Lemma 1, Propositions 2–6, Theorems 7, 8, 11 and 12, and the discussion before Theorem 12) state the formulas $wDCJ(g_1, g_2) = n - n_b = n - c$ when all cycles are balanced and $wDCJ(g_1, g_2) = n - c + 2m$ in general, where $m$ is the minimum number of cycle merges needed to turn the unbalanced cycles into balanced ones; equivalently, $c - m$ is attained by partitioning the multiset of imbalances of the unbalanced cycles into the maximum number of zero-sum parts. They prove strong NP-completeness by reduction from 3-Partition, the $\frac{4}{3}$-approximation by merging zero-sum pairs, then (approximately) zero-sum triples, then all remaining unbalanced cycles, and an $O^*(3^{n_u})$ Held–Karp-type dynamic programme over subsets of unbalanced cycles. A wDCJ cuts two edges $ab$, $cd$ and reconnects them as $ac$, $bd$ (or $ad$, $bc$), splitting the total weight $w(ab) + w(cd)$ between the two new edges at the cut positions.

The double-cut-and-join distance formula enters as a hypothesis, which loses nothing: it is a theorem (the [double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md)), so the statement holds as the source states it. Item 5 computes the distance in time polynomial in the input length and in $3^{n_u}$, that is in time $2^{O(n_u)} \cdot \mathrm{poly}(|x|)$: the base $3$ of the source's bound $O^*(3^{n_u})$, which counts the operations of a random-access machine, is not kept.

## Expansion

A wDCJ changes the number of cycles by $+1$ (split), $-1$ (merge) or $0$, so $wDCJ \ge n - c$. In a balanced cycle of length at least $4$ there are consecutive edges $e, f, g$ with $e, g \in g_1$ and $w(e) + w(g) \ge w(f)$, which allows a split into two balanced cycles; hence only balanced splits are needed when all cycles are balanced. An unbalanced cycle can never become trivial, and splits cannot repair imbalance, so imbalances must first be cancelled by merges. Optimal scenarios use no cycle freezes, perform merges before splits and never merge a balanced cycle, giving $m$ merges followed by $n - (c - m)$ splits. The minimum $m$ is a maximum zero-sum set partition problem, which encodes 3-Partition.

## Sources

- G. Fertin, G. Jean and E. Tannier, "Algorithms for computing the double cut and join distance on both gene order and intergenic sizes", *Algorithms for Molecular Biology* 12 (2017), Statement of the problem, Lemma 1, Propositions 2–6, Theorem 7, Theorem 8, Theorem 11 and Theorem 12. <https://doi.org/10.1186/s13015-017-0107-y> (PMC5460591)
