# Hong–Kung red–blue I/O lower bound for classical matrix multiplication

Any classical $n \times n$ matrix-multiplication DAG evaluated in the red–blue pebble game with $S$ red pebbles performs at least $\Omega(n^3 / \sqrt{S})$ I/O operations, because each block of a $2S$-partition can evaluate at most $(2S)^{3/2}$ elementary products by the Loomis–Whitney inequality.

Let $G_{\mathrm{MM}}(n)$ be any computation DAG for multiplying two $n \times n$ matrices $A$ and $B$ via the $n^3$ distinct elementary products $A_{ik} B_{kj}$ ($1 \le i, j, k \le n$) summed into $C_{ij} = \sum_{k=1}^n A_{ik} B_{kj}$ with disjoint summation trees (Hong and Kung's independent evaluation of multivariate expressions, Section 6). Let $S \ge 3$ be the number of red pebbles.

**Theorem (Hong–Kung Lemma 6.1 and Corollary 6.2; Irony–Toledo–Tiskin Lemma 2.2).**

**1. Per-block product bound (via Irony–Toledo–Tiskin, Lemma 2.2).** In every valid [$2S$-partition](s-partition-of-a-computation-dag.md) $\{V_1, \dots, V_h\}$ of $G_{\mathrm{MM}}(n)$, combining the $2S$ dominator/minimum bounds with the Loomis–Whitney product bound of Irony, Toledo, and Tiskin (Lemma 2.2) shows that each subset $V_r$ contains at most $(2S)^{3/2} = 2\sqrt{2}\, S^{3/2}$ elementary product vertices $A_{ik} B_{kj}$.

**2. I/O lower bound (Hong–Kung, Corollary 6.2).** Consequently, $P(2S) \ge n^3 / (2\sqrt{2}\, S^{3/2})$, and for $n^3 > 2\sqrt{2}\, S^{3/2}$ the minimum I/O cost in the [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md) satisfies

$$
Q\bigl(G_{\mathrm{MM}}(n), S\bigr) \ge S\bigl(P(2S) - 1\bigr) \ge \frac{n^3}{2\sqrt{2}\,\sqrt{S}} - S = \Omega\!\left(\frac{n^3}{\sqrt{S}}\right).
$$

## Proof sketch

Fix any subset $V_r$ of a $2S$-partition, with dominator set $D_r$ ($|D_r| \le 2S$) and minimum set $M_r$ ($|M_r| \le 2S$). Let $\Sigma_r \subseteq \{1,\dots,n\}^3$ be the set of triples $(i, j, k)$ whose product vertex $A_{ik} B_{kj}$ lies in $V_r$. Each $(i, k)$ appearing in $\Sigma_r$ requires an input path from $A_{ik}$ into $V_r$ to pass through $D_r$, so the projection $\pi_{ik}(\Sigma_r)$ has size at most $|D_r| \le 2S$; symmetrically $|\pi_{jk}(\Sigma_r)| \le 2S$. Every $(i, j)$ appearing in $\Sigma_r$ contributes to the summation tree for $C_{ij}$, whose disjointness implies that the highest vertex of $V_r$ in $C_{ij}$'s summation tree belongs to $M_r$, so $|\pi_{ij}(\Sigma_r)| \le |M_r| \le 2S$. By the [three-dimensional discrete Loomis–Whitney inequality](../../../Combinatorics/extremal-set-theory/loomis-whitney-and-brascamp-lieb-inequalities/card-sq-le-card-mul-card-mul-card.md),

$$
|\Sigma_r|^2 \le |\pi_{ik}(\Sigma_r)| \cdot |\pi_{jk}(\Sigma_r)| \cdot |\pi_{ij}(\Sigma_r)| \le (2S)^3,
$$

whence $|\Sigma_r| \le (2S)^{3/2}$. Summing over $r = 1, \dots, h$ gives $h \ge n^3 / (2S)^{3/2}$, and [Hong–Kung's $S$-partition theorem](hong-kung-s-partition-io-lower-bound.md) yields $Q \ge S(h - 1) \ge n^3 / (2\sqrt{2}\sqrt{S}) - S$.

## Depends on

- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)

## Proof depends on

- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)
- [Discrete Loomis–Whitney inequality (three dimensions)](../../../Combinatorics/extremal-set-theory/loomis-whitney-and-brascamp-lieb-inequalities/card-sq-le-card-mul-card-mul-card.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 6, Lemma 6.1 and Corollary 6.2.
- D. Irony, S. Toledo and A. Tiskin, "Communication Lower Bounds for Distributed-Memory Matrix Multiplication", *Journal of Parallel and Distributed Computing* 64(9):1017–1026, 2004, [doi:10.1016/j.jpdc.2004.03.021](https://doi.org/10.1016/j.jpdc.2004.03.021), Lemma 2.1 and Lemma 2.2.
