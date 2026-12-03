# Compression lowers a proportional default threshold

Consider a payment system $(L, b)$ and its $\mu$-compressed version $(L^{\mathcal{C}, \mu}, b^{\mathcal{C}, \mu, \gamma})$, with a valuation function $\mathbb{V}$ with parameter $k \ge 0$, so that a node $i$ defaults when its greatest re-evaluated equity is below $k \bar L_i$, respectively $k \bar L^{\mathcal{C}, \mu}_i$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md).

**Theorem.**

1. For every node $i$, $k \bar L^{\mathcal{C}, \mu}_i \le k \bar L_i$, with strict inequality for every node of the cycle when $k > 0$ and $V > 0$.
2. Let $\ell \in (0, 1)$. For a node with $E_i + \bar L_i > 0$, the leverage condition $E_i / (E_i + \bar L_i) \ge \ell$ holds if and only if $E_i \ge k \bar L_i$ with $k = \ell / (1 - \ell)$. For $\ell = 0.03$, $k = 3/97$.

*Proof.*

1. By [compression reduces obligations and gross positions](compression-reduces-obligations-and-gross-positions.md), part 3, applied to $L = V X$: $\bar L^{\mathcal{C}, \mu}_i = \bar L_i - V\mu$ on the cycle and $\bar L_i$ otherwise. Multiply by $k \ge 0$; on the cycle the difference is $k V \mu$, which is positive when $k > 0$ and $V > 0$.
2. Multiplying by $E_i + \bar L_i > 0$, the condition is $E_i \ge \ell E_i + \ell \bar L_i$, that is, $(1 - \ell) E_i \ge \ell \bar L_i$; divide by $1 - \ell > 0$. $\square$

With $k = 0$ the threshold is $0$ in both systems, so compression does not change it.

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): default with parameter $k$.

## Proof depends on

- [Compression reduces obligations and gross positions](compression-reduces-obligations-and-gross-positions.md): the compressed total obligations (part 3).

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Appendix A, Remark A.1, where the threshold $k = 3/97$ models a minimum leverage ratio of $3\%$ with $E^*$ standing for tier 1 capital and $E^* + \bar L$ for exposures.
