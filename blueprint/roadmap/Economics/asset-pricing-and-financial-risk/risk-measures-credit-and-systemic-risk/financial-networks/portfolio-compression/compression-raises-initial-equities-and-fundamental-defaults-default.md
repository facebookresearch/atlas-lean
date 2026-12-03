# Compression raises initial equities, and fundamental defaults default

Consider a payment system $(L, b)$ with $L = V X$, initial margin parameter $J$, a conservative compression network cycle $\mathcal{C}$ of $X$ with node set $\mathcal{C}_{\text{nodes}}$, $0 < \mu \le \mu_{\max}$, $\gamma \in [0, 1]$, the compressed system $(L^{\mathcal{C}, \mu}, b^{\mathcal{C}, \mu, \gamma})$, a valuation function $\mathbb{V}$ with parameter $k \ge 0$, and the greatest re-evaluated equities $E^*$ and $E^{\mathcal{C}, \mu; \gamma; *}$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md) and [greatest re-evaluated equity](greatest-re-evaluated-equity.md). The *initial equities* are

$$
E^{(0)}_i = b_i + \sum_j L_{ji} - \bar L_i , \qquad E^{(0); \gamma}_i = b^{\mathcal{C}, \mu, \gamma}_i + \sum_j L^{\mathcal{C}, \mu}_{ji} - \bar L^{\mathcal{C}, \mu}_i ,
$$

the equities when every node pays in full. A node $i$ is in *fundamental default* before compression if $E^{(0)}_i < k \bar L_i$, and after compression if $E^{(0); \gamma}_i < k \bar L^{\mathcal{C}, \mu}_i$.

**Theorem.**

1. $E^{(0); \gamma}_i = E^{(0)}_i + \gamma \mu J$ for $i \in \mathcal{C}_{\text{nodes}}$ and $E^{(0); \gamma}_i = E^{(0)}_i$ otherwise. In particular $E^{(0)} = E^{(0); 0} \le E^{(0); \gamma}$ for every $\gamma \in [0, 1]$.
2. Every node in fundamental default before compression defaults before compression, $E^*_i < k \bar L_i$, and every node in fundamental default after compression defaults after compression, $E^{\mathcal{C}, \mu; \gamma; *}_i < k \bar L^{\mathcal{C}, \mu}_i$.

*Proof.*

1. Compression subtracts $V\mu$ from $L_{ij}$ exactly on the cycle's edges. A node $i \in \mathcal{C}_{\text{nodes}}$ is the tail of one cycle edge and the head of one, so $\sum_j L^{\mathcal{C}, \mu}_{ji} = \sum_j L_{ji} - V\mu$ and $\bar L^{\mathcal{C}, \mu}_i = \bar L_i - V\mu$, while $b^{\mathcal{C}, \mu, \gamma}_i = b_i + \gamma J \mu$; a node off the cycle keeps its row, its column and its buffer. Hence the claimed formula, and $\gamma \mu J \ge 0$.
2. $E^{(0)} = b + \bar A - \bar L$ is the greatest element of the order interval on which $E^*$ is a fixed point, so $E^* \le E^{(0)}$. If $E^{(0)}_i < k \bar L_i$, then $E^*_i \le E^{(0)}_i < k \bar L_i$. The same argument applies to the compressed system, whose initial equity $E^{(0); \gamma}$ is the greatest element of its own order interval. $\square$

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment systems, compressed obligations and buffers, and default.
- [Greatest re-evaluated equity](greatest-re-evaluated-equity.md): the greatest re-evaluated equities and their order intervals.

## Proof depends on

- The page states and checks every step.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Definition 4.3 (initial equity), Definition 4.4 (fundamental and contagious defaults), Lemma 4.5 and Lemma B.4, with their proofs in Appendix B; Definition 3.4 (compressed obligations and buffer).
