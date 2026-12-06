# Product vertices in a block of a 2S-partition of matrix multiplication

Each block of a $2S$-partition of a classical matrix-multiplication DAG contains $O(S^{3/2})$ elementary products.

Let $G_{\mathrm{MM}}(n)$ be any computation DAG for multiplying two $n \times n$ matrices $A$ and $B$ via the $n^3$ distinct elementary products $A_{ik} B_{kj}$ ($1 \le i, j, k \le n$) summed into $C_{ij} = \sum_{k=1}^n A_{ik} B_{kj}$ with disjoint summation trees (Hong and Kung's independent evaluation of multivariate expressions, Section 6). Let $S \ge 3$ be the number of red pebbles.

**Theorem (derived in the proof of Hong–Kung's Theorem 6.1).** There is a constant $c$, independent of $n$ and $S$, such that in every valid [$2S$-partition](s-partition-of-a-computation-dag.md) $\{V_1, \dots, V_h\}$ of $G_{\mathrm{MM}}(n)$ each subset $V_r$ contains at most $c\, S^{3/2}$ elementary product vertices $A_{ik} B_{kj}$.

## Remarks

Hong and Kung's Lemma 6.1 states $H(S) = O(S^{3/2})$ for the $S$-combination number $H$ of the matrix-multiplication computation; the per-block form above is the step of the proof of their Theorem 6.1 that uses it.

With the three-dimensional Loomis–Whitney inequality, as in Irony, Toledo and Tiskin (Lemma 2.2), one may take $c = 2\sqrt{2}$, that is, at most $(2S)^{3/2}$ products per subset; this constant is derived here and is not stated by Hong and Kung.

## Proof sketch

Fix any subset $V_r$ of a $2S$-partition, with dominator set $D_r$ ($|D_r| \le 2S$) and minimum set $M_r$ ($|M_r| \le 2S$). Let $\Sigma_r \subseteq \{1,\dots,n\}^3$ be the set of triples $(i, j, k)$ whose product vertex $A_{ik} B_{kj}$ lies in $V_r$. Each $(i, k)$ appearing in $\Sigma_r$ requires an input path from $A_{ik}$ into $V_r$ to pass through $D_r$, so the projection $\pi_{ik}(\Sigma_r)$ has size at most $|D_r| \le 2S$; symmetrically $|\pi_{jk}(\Sigma_r)| \le 2S$. Every $(i, j)$ appearing in $\Sigma_r$ contributes to the summation tree for $C_{ij}$, whose disjointness implies that the highest vertex of $V_r$ in $C_{ij}$'s summation tree belongs to $M_r$, so $|\pi_{ij}(\Sigma_r)| \le |M_r| \le 2S$. By the [three-dimensional discrete Loomis–Whitney inequality](../../../Combinatorics/extremal-set-theory/loomis-whitney-and-brascamp-lieb-inequalities/card-sq-le-card-mul-card-mul-card.md),

$$
|\Sigma_r|^2 \le |\pi_{ik}(\Sigma_r)| \cdot |\pi_{jk}(\Sigma_r)| \cdot |\pi_{ij}(\Sigma_r)| \le (2S)^3,
$$

whence $|\Sigma_r| \le (2S)^{3/2}$.

## Depends on

- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)

## Proof depends on

- [Discrete Loomis–Whitney inequality (three dimensions)](../../../Combinatorics/extremal-set-theory/loomis-whitney-and-brascamp-lieb-inequalities/card-sq-le-card-mul-card-mul-card.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 6, Lemma 6.1 and the proof of Theorem 6.1.
- D. Irony, S. Toledo and A. Tiskin, "Communication Lower Bounds for Distributed-Memory Matrix Multiplication", *Journal of Parallel and Distributed Computing* 64(9):1017–1026, 2004, [doi:10.1016/j.jpdc.2004.03.021](https://doi.org/10.1016/j.jpdc.2004.03.021), Lemma 2.1 and Lemma 2.2.
