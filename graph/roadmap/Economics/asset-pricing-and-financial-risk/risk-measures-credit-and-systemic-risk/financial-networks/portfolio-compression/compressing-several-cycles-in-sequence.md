# Compressing several cycles in sequence

Consider a liabilities matrix $X$ and $m \ge 1$ compression network cycles $\mathcal{C}^{(1)}, \dots, \mathcal{C}^{(m)}$ along which conservative compression can be carried out one after another, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). Cycle $\mathcal{C}^{(n)}$ is a conservative compression network cycle of the matrix obtained after compressing $\mathcal{C}^{(1)}, \dots, \mathcal{C}^{(n-1)}$, and it is compressed by some $\mu_n$ in $(0, \mu^{\max}_n]$, where $\mu^{\max}_n$ is its maximal capacity there. Fix $V, J \ge 0$, buffers $b$, $\gamma \in [0, 1]$ and a valuation function $\mathbb{V}$ with parameter $k$. Write:

- $(L, b)$ for the payment system of $X$, with greatest re-evaluated equity $E^*$ ([greatest re-evaluated equity](greatest-re-evaluated-equity.md)) and default set $\mathcal{D}^{(0)}$;
- $E^{(n)}$, $\bar L^{(n)}$ and $\mathcal{D}^{(n)}$ for the greatest re-evaluated equity, the total obligations and the default set after compressing $\mathcal{C}^{(1)}, \dots, \mathcal{C}^{(n)}$, so that $E^{(0)} = E^*$ and $\bar L^{(0)} = \bar L$;
- $\mathcal{C}_{\text{all}}$ for the union of the cycles' node sets.

**Theorem.** Suppose that one of the following holds.

1. No node of $\mathcal{C}_{\text{all}}$ defaults before compression: $\mathcal{D}^{(0)} \cap \mathcal{C}_{\text{all}} = \emptyset$.
2. For every $n = 1, \dots, m$ and every node $i$ of $\mathcal{C}^{(n)}$, $\mathbb{V}((E^{(n)}_i + \bar L^{(n)}_i)/\bar L^{(n)}_i)$ $\ge \mathbb{V}((E^{(n-1)}_i + \bar L^{(n-1)}_i)/\bar L^{(n-1)}_i)$.
3. $\mathbb{V} = \mathbb{V}^{\text{zero}; \tilde J}$ for some $\tilde J \in [0, 1]$ ([special valuation functions](special-valuation-functions.md)).

Then compressing $\mathcal{C}^{(1)}, \dots, \mathcal{C}^{(m)}$ in sequence reduces systemic risk: $\mathcal{D}^{(m)} \subseteq \mathcal{D}^{(m-1)} \subseteq \dots$ $\subseteq \mathcal{D}^{(0)}$.


## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): compression cycles, payment systems and default.
- [Greatest re-evaluated equity](greatest-re-evaluated-equity.md): the greatest re-evaluated equities.
- [Special valuation functions](special-valuation-functions.md): the zero-recovery valuation function.

## Proof depends on

- [Portfolio compression and systemic risk](portfolio-compression-and-systemic-risk.md): part 4, the three sufficient conditions for one cycle, applied at each step.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 4.4, Proposition 4.13 ((37)–(38)) and its proof in Appendix B.
