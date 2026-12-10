# Nodes whose obligations compression removes

Consider a payment system $(L, b)$ with $L = V X$ and its $\mu$-compressed obligations $L^{\mathcal{C}, \mu}$, for a conservative compression network cycle $\mathcal{C}$ of $X$ with node set $\mathcal{C}_{\text{nodes}}$ and $0 < \mu \le \mu_{\max}$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). For $j \in \mathcal{C}_{\text{nodes}}$ let $\operatorname{suc}(j)$ be its successor on the cycle.

**Theorem.** Let $j$ be a node with $\bar L_j > 0$ and $\bar L^{\mathcal{C}, \mu}_j = 0$. Then $j \in \mathcal{C}_{\text{nodes}}$, $\bar L_j = \mu V$, $L_{j \operatorname{suc}(j)} = \mu V$ and $L_{ji} = 0$ for every $i \ne \operatorname{suc}(j)$.

*Proof.* A node off the cycle keeps its row of $L$, so $\bar L^{\mathcal{C}, \mu}_j \ne \bar L_j$ forces $j \in \mathcal{C}_{\text{nodes}}$. Its row changes only in the entry $s = \operatorname{suc}(j)$, by $-\mu V$, so $0 = \bar L^{\mathcal{C}, \mu}_j = \bar L_j - \mu V$, that is, $\bar L_j = \mu V$. Since $L^{\mathcal{C}, \mu}_{js} = L_{js} - \mu V \ge 0$,

$$
\mu V = \bar L_j = L_{js} + \sum_{i \ne s} L_{ji} \ge \mu V + \sum_{i \ne s} L_{ji} ,
$$

so $L_{ji} = 0$ for $i \ne s$ and $L_{js} = \mu V$. $\square$

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment obligations and their compressed version.

## Proof depends on

- The page states and checks every step.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Appendix B, Lemma B.2 and its proof.
