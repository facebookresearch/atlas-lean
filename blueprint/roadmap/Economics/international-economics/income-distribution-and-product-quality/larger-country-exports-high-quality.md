# Larger country exports high quality in the two-quality trade equilibrium

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), with $0 < L < H$ and Assumption 1 of the model ($\theta_L < \theta_H$), suppose that the two countries have the same income distribution, $G^R = G^P$, and that $R$ is larger, $N^R > N^P$. Suppose also that the trade equilibrium with incomplete specialization exists. For each country $k$ and quality $q$ let

$$d^k_q = N^k\,\mathbb E^k\Bigl[\frac{(\tilde n^k_q)^{\theta_q - 1}\phi_q(y)}{(\tilde n^k_L)^{\theta_L}\phi_L(y) + (\tilde n^k_H)^{\theta_H}\phi_H(y)}\Bigr]$$

be the domestic sales of a firm of country $k$, so that each of its varieties sells $\lambda_qd^l_q$ in the other country $l$, and let $X_q = \lambda_qd^P_qn^R_q - \lambda_qd^R_qn^P_q$ be the net exports of quality $q$ from $R$ to $P$.

**Theorem.** $X_H > 0$: the larger country is a net exporter of the high-quality good.

**Proof.** *Net exports.* The equilibrium conditions say $d^R_q = d^P_q = x_q/(1 + \lambda_q)$, so $X_q = \frac{\lambda_qx_q}{1 + \lambda_q}(n^R_q - n^P_q)$, which by part 3 of the [trade-equilibrium theorem](trade-equilibrium-with-incomplete-specialization.md) has the sign of $\tilde n^R_q - \tilde n^P_q$. It remains to show $\tilde n^R_H > \tilde n^P_H$.

*Reduction to one variable.* Write $x'_q = x_q/(1 + \lambda_q)$. As in the proof of the [unique autarky equilibrium](unique-autarky-equilibrium-with-two-qualities.md), applied with $x'_q$ in place of $x_q$, the positive solution in country $k$ is $\tilde n^k_L = t^kN^k/x'_L$, $\tilde n^k_H = (1 - t^k)N^k/x'_H$, where $t^k \in (0, 1)$ is the unique zero of $h^k(t) = \mathbb E[r^k(y; t)] - t$ (the expectation under the common distribution $G^R = G^P$), with

$$r^k(y; t) = \frac{1}{1 + \beta^k(t)\,\phi_H(y)/\phi_L(y)}, \qquad \beta^k(t) = \frac{\bigl((1 - t)N^k/x'_H\bigr)^{\theta_H}}{\bigl(tN^k/x'_L\bigr)^{\theta_L}} = \frac{\bigl((1 - t)/x'_H\bigr)^{\theta_H}}{\bigl(t/x'_L\bigr)^{\theta_L}}\,(N^k)^{\theta_H - \theta_L};$$

that proof also shows that $h^k$ is continuous, positive near $0$ and negative near $1$, so by the intermediate value theorem $h^k > 0$ on $(0, t^k)$ and $h^k < 0$ on $(t^k, 1)$.

*Comparison.* Fix $t \in (0, 1)$. Since $\theta_H - \theta_L > 0$ and $N^R > N^P$, $\beta^R(t) > \beta^P(t)$, so $r^R(y; t) < r^P(y; t)$ for every income $y$. Both functions take values in $(0, 1)$, so $\mathbb E[r^P(y; t) - r^R(y; t)] > 0$, the expectation of a positive function; hence $h^R(t) < h^P(t)$ for every $t \in (0, 1)$.

*Conclusion.* $h^P(t^R) > h^R(t^R) = 0$, so $t^R \in (0, t^P)$ by the sign pattern of $h^P$. Therefore $\tilde n^R_H = (1 - t^R)N^R/x'_H > (1 - t^P)N^P/x'_H = \tilde n^P_H$.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, footnote 21 on p. 739 (net exports proportional to $\tilde n^R_q - \tilde n^P_q$), the market-size discussion on p. 739, Proposition 2(i) on p. 740, and the autarky comparative statics of Section III and Appendix B.1 (market size). The source compares autarky equilibria by local comparative statics (a marginal increase in $N$); the page compares the two given sizes, and assumes the incomplete-specialization equilibrium exists (the source's "trade costs are sufficiently high"). Proposition 2(i)'s remark that the larger country may export or import the low-quality good on net is not stated here. Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
