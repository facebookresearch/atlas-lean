# Richer country exports high quality in the two-quality trade equilibrium

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), with $0 < L < H$, suppose that incomes are nonnegative (they are endowments of effective labor), so that $G^R$ and $G^P$ are distribution functions on $[0, \infty)$. Suppose that the countries have the same population, $N^R = N^P = N$, and that the income distribution of $R$ strictly first-order stochastically dominates that of $P$: $G^R(y) < G^P(y)$ for all $y$. Suppose also that the trade equilibrium with incomplete specialization exists. For each country $k$ and quality $q$ let

$$d^k_q = N\,\mathbb E^k\Bigl[\frac{(\tilde n^k_q)^{\theta_q - 1}\phi_q(y)}{(\tilde n^k_L)^{\theta_L}\phi_L(y) + (\tilde n^k_H)^{\theta_H}\phi_H(y)}\Bigr]$$

be the domestic sales of a firm of country $k$, so that each of its varieties sells $\lambda_qd^l_q$ in the other country $l$, and let $X_q = \lambda_qd^P_qn^R_q - \lambda_qd^R_qn^P_q$ be the net exports of quality $q$ from $R$ to $P$.

**Theorem.** $X_H > 0$ and $X_L < 0$: the richer country is a net exporter of the high-quality good and a net importer of the low-quality good.


## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Layer-cake formula for powers](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, footnote 21 on p. 739 (net exports proportional to $\tilde n^R_q - \tilde n^P_q$), the discussion of first-order stochastic dominance on p. 739, Proposition 2(ii) on p. 740, and the autarky comparative statics of Section III and Appendix B.2. The source compares autarky equilibria by local comparative statics (a marginal first-order shift) and states $G^R(y) < G^P(y)$ for all $y$; the page proves the comparison between the two given distributions, under weak dominance with strict inequality at one income, and assumes the incomplete-specialization equilibrium exists (the source's "trade costs are sufficiently high"). Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
- Parts (i) (a larger country) and (iii) (a mean-preserving spread) of Proposition 2 are not stated here.
