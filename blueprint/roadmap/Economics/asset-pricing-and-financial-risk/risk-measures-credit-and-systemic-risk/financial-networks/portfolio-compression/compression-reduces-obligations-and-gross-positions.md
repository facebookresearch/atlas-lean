# Compression reduces obligations and gross positions

Consider a liabilities matrix $X$ with zero diagonal and a conservative compression network cycle $\mathcal{C}$ of $X$ with node set $\mathcal{C}_{\text{nodes}}$, edge set $\mathcal{C}_{\text{edges}}$ and maximal capacity $\mu_{\max} > 0$, and the $\mu$-compressed liabilities matrix $X^{\mathcal{C}, \mu}$ for $0 < \mu \le \mu_{\max}$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). Write $\bar L^{(X)}_i = \sum_j X_{ij}$ for the total nominal obligations of node $i$.

**Theorem.**

1. $X^{\mathcal{C}, \mu}$ is a liabilities matrix: $X^{\mathcal{C}, \mu}_{ij} \ge 0$ for all $i, j$ and $X^{\mathcal{C}, \mu}_{ii} = 0$ for all $i$.
2. $X^{\mathcal{C}, \mu}_{ij} \le X_{ij}$ for all $i, j$.
3. $\bar L^{(X^{\mathcal{C}, \mu})}_i = \bar L^{(X)}_i - \mu$ for $i \in \mathcal{C}_{\text{nodes}}$, and $\bar L^{(X^{\mathcal{C}, \mu})}_i = \bar L^{(X)}_i$ otherwise; the same holds for the total claims $\sum_j X_{ji}$.
4. The gross position $\sum_j X_{ji} + \bar L^{(X)}_i$ of every node does not increase under compression, and it decreases by exactly $2\mu > 0$ for every $i \in \mathcal{C}_{\text{nodes}}$.

*Proof.* Compression subtracts $\mu$ from $X_{ij}$ exactly for the edges $(i, j) \in \mathcal{C}_{\text{edges}}$ and leaves all other entries unchanged.

1. For an edge $(i, j) \in \mathcal{C}_{\text{edges}}$, $X^{\mathcal{C}, \mu}_{ij} = X_{ij} - \mu \ge \mu_{\max} - \mu \ge 0$, since $\mu_{\max}$ is the minimum of $X$ over the cycle's edges. The cycle consists of distinct vertices, so it contains no edge $(i, i)$ and the diagonal is unchanged.
2. Every entry is unchanged or decreased by $\mu > 0$.
3. A node $i \in \mathcal{C}_{\text{nodes}}$ is the tail of exactly one cycle edge $(i, \operatorname{suc}(i))$ and the head of exactly one cycle edge $(\operatorname{pred}(i), i)$, since the cycle visits each of its vertices once. Hence its row sum and its column sum each decrease by $\mu$. A node not on the cycle is the tail or head of no cycle edge.
4. By part 3, the gross position of $i$ decreases by $2\mu$ if $i \in \mathcal{C}_{\text{nodes}}$ and is unchanged otherwise. $\square$

Part 3 also gives the conservation of net positions $\sum_j X_{ji} - \bar L^{(X)}_i$, which the definition page checks directly.

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): liabilities matrices, conservative compression network cycles and the $\mu$-compressed matrix.

## Proof depends on

- The page states and checks every step.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Appendix B, Lemma B.1 (parts 1–3, 5 and 6; part 4, the conservation of net positions, is on the definition page) and its proof; Definition 2.1.
