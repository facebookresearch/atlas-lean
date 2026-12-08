# Compression shifts relative obligations away from the cycle

Consider a payment system $(L, b)$ with $L = V X$ and its $\mu$-compressed version $L^{\mathcal{C}, \mu}$ for a conservative compression network cycle $\mathcal{C}$ of $X$ with node set $\mathcal{C}_{\text{nodes}}$ and $0 < \mu \le \mu_{\max}$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). The *relative payment obligation matrices* are $\Pi_{ij} = L_{ij} / \bar L_i$ if $\bar L_i > 0$ and $\Pi_{ij} = 0$ otherwise, and $\Pi^{\mathcal{C}, \mu}$ is defined in the same way from $L^{\mathcal{C}, \mu}$. For $i \in \mathcal{C}_{\text{nodes}}$, let $\operatorname{suc}(i)$ be its successor on the cycle.

**Theorem.** For every $i \in \mathcal{C}_{\text{nodes}}$,

$$
\Pi^{\mathcal{C}, \mu}_{i \operatorname{suc}(i)} \le \Pi_{i \operatorname{suc}(i)} , \qquad \Pi^{\mathcal{C}, \mu}_{ij} \ge \Pi_{ij} \quad (j \ne \operatorname{suc}(i)),
$$

and $\Pi^{\mathcal{C}, \mu}_{ij} = \Pi_{ij}$ for every $i \notin \mathcal{C}_{\text{nodes}}$ and every $j$.

*Proof.* A node off the cycle keeps its row of $L$, hence its row of $\Pi$. Let $i \in \mathcal{C}_{\text{nodes}}$ and $s = \operatorname{suc}(i)$. Its row changes only in the entry $s$: $L^{\mathcal{C}, \mu}_{is} = L_{is} - V\mu$ and $\bar L^{\mathcal{C}, \mu}_i = \bar L_i - V\mu$. If $V = 0$, both rows of $\Pi$ vanish. Let $V > 0$, so $\bar L_i \ge L_{is} = V X_{is} > 0$.

- If $\bar L^{\mathcal{C}, \mu}_i > 0$: for $0 \le a \le b$ and $0 \le x < b$, $(a - x)/(b - x) \le a/b$, since $(a - x) b \le a (b - x)$ reduces to $a \le b$. With $a = L_{is}$, $b = \bar L_i$ and $x = V\mu$, this gives $\Pi^{\mathcal{C}, \mu}_{is} \le \Pi_{is}$. For $j \ne s$, $L_{ij} / (\bar L_i - V\mu) \ge L_{ij} / \bar L_i$.
- If $\bar L^{\mathcal{C}, \mu}_i = 0$: the row of $\Pi^{\mathcal{C}, \mu}$ vanishes, so $\Pi^{\mathcal{C}, \mu}_{is} = 0 \le \Pi_{is}$. Also $\bar L_i = V\mu \le L_{is}$, so $L_{ij} = 0$ and $\Pi_{ij} = 0 = \Pi^{\mathcal{C}, \mu}_{ij}$ for $j \ne s$. $\square$

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment obligations and their compressed version.

## Proof depends on

- The page states and checks every step.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 4.3.2, Proposition 4.11 and its proof in Appendix B.
