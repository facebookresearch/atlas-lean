# Iteration from the initial equity converges to the greatest re-evaluated equity

Consider a payment system $(L, b)$ with total obligations $\bar L$ and total claims $\bar A$, a valuation function $\mathbb{V}$ with parameter $k \ge 0$, the order interval $\mathcal{D} = [b - \bar L, b + \bar A - \bar L]$ and the re-evaluation map $\Phi$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md), and let $E^*$ be the greatest re-evaluated equity of [greatest re-evaluated equity](greatest-re-evaluated-equity.md). Define the *initial equity* $E^{(0)} = b + \bar A - \bar L$, so that $E^{(0)}_i = b_i + \sum_j L_{ji} - \bar L_i$, and $E^{(n)} = \Phi(E^{(n-1)})$ for $n \ge 1$.

**Theorem.** The sequence $(E^{(n)})$ is non-increasing, $E^{(n+1)} \le E^{(n)}$ componentwise for every $n$, and converges to $E^*$. The same holds for the compressed system $(L^{\mathcal{C}, \mu}, b^{\mathcal{C}, \mu, \gamma})$, with initial equity $b^{\mathcal{C}, \mu, \gamma} + \bar A^{\mathcal{C}, \mu}$ $- \bar L^{\mathcal{C}, \mu}$ and its own re-evaluation map.


## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment systems, valuation functions and the re-evaluation map.
- [Greatest re-evaluated equity](greatest-re-evaluated-equity.md): the greatest re-evaluated equity $E^*$, and facts 2 and 3 ($\Phi$ is a monotone self-map of $\mathcal{D}$).

## Proof depends on

- Facts 2 and 3 of the greatest re-evaluated equity theorem, linked under Depends on; the remaining steps are checked on the page.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Appendix B, Lemma B.3 and its proof, which cites Veraart (2020, Lemma A.1 and Theorem 2.6); Definition 3.6 (right-continuity of $r$ and $\mathbb{V}$) and Definition 4.3 (initial equity). This page proves the lemma directly from the monotonicity and right-continuity, without the 2020 reference.
