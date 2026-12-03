# Iteration from the initial equity converges to the greatest re-evaluated equity

Consider a payment system $(L, b)$ with total obligations $\bar L$ and total claims $\bar A$, a valuation function $\mathbb{V}$ with parameter $k \ge 0$, the order interval $\mathcal{D} = [b - \bar L, b + \bar A - \bar L]$ and the re-evaluation map $\Phi$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md), and let $E^*$ be the greatest re-evaluated equity of [greatest re-evaluated equity](greatest-re-evaluated-equity.md). Define the *initial equity* $E^{(0)} = b + \bar A - \bar L$, so that $E^{(0)}_i = b_i + \sum_j L_{ji} - \bar L_i$, and $E^{(n)} = \Phi(E^{(n-1)})$ for $n \ge 1$.

**Theorem.** The sequence $(E^{(n)})$ is non-increasing, $E^{(n+1)} \le E^{(n)}$ componentwise for every $n$, and converges to $E^*$. The same holds for the compressed system $(L^{\mathcal{C}, \mu}, b^{\mathcal{C}, \mu, \gamma})$, with initial equity $b^{\mathcal{C}, \mu, \gamma} + \bar A^{\mathcal{C}, \mu}$ $- \bar L^{\mathcal{C}, \mu}$ and its own re-evaluation map.

*Proof.* $E^{(0)}$ is the greatest element of $\mathcal{D}$, and $\Phi$ is a monotone self-map of $\mathcal{D}$ (facts 2 and 3 of the greatest re-evaluated equity theorem). Hence $E^{(1)} = \Phi(E^{(0)}) \le E^{(0)}$, and if $E^{(n+1)} \le E^{(n)}$ then $E^{(n+2)} = \Phi(E^{(n+1)}) \le \Phi(E^{(n)}) = E^{(n+1)}$. The sequence stays in $\mathcal{D}$, so it is bounded below by $b - \bar L$ and converges componentwise to some $\bar E \in \mathcal{D}$.

$\bar E$ is a fixed point of $\Phi$. For every $j$ with $\bar L_j > 0$, the arguments $(E^{(n)}_j + \bar L_j) / \bar L_j$ decrease to $(\bar E_j + \bar L_j) / \bar L_j$. The valuation function $\mathbb{V}$ is right-continuous: on $[1 + k, \infty)$ it is constant $1$, and on $(-\infty, 1 + k)$ it equals the right-continuous $r$. A right-continuous function is continuous along decreasing sequences, so $\mathbb{V}((E^{(n)}_j + \bar L_j) / \bar L_j)$ $\to \mathbb{V}((\bar E_j + \bar L_j) / \bar L_j)$, and therefore $\Phi(E^{(n)}) \to \Phi(\bar E)$. Since $\Phi(E^{(n)}) = E^{(n+1)} \to \bar E$, $\Phi(\bar E) = \bar E$.

$\bar E$ is the greatest fixed point. If $E \in \mathcal{D}$ and $\Phi(E) = E$, then $E \le E^{(0)}$, and by induction and monotonicity $E = \Phi^n(E) \le \Phi^n(E^{(0)}) = E^{(n)}$ for every $n$, so $E \le \bar E$. Hence $\bar E = E^*$. The argument for the compressed system is the same, with its own data and order interval. $\square$

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment systems, valuation functions and the re-evaluation map.
- [Greatest re-evaluated equity](greatest-re-evaluated-equity.md): the greatest re-evaluated equity $E^*$, and facts 2 and 3 ($\Phi$ is a monotone self-map of $\mathcal{D}$).

## Proof depends on

- Facts 2 and 3 of the greatest re-evaluated equity theorem, linked under Depends on; the remaining steps are checked on the page.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Appendix B, Lemma B.3 and its proof, which cites Veraart (2020, Lemma A.1 and Theorem 2.6); Definition 3.6 (right-continuity of $r$ and $\mathbb{V}$) and Definition 4.3 (initial equity). This page proves the lemma directly from the monotonicity and right-continuity, without the 2020 reference.
