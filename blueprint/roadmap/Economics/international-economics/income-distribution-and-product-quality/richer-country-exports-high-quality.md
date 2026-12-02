# Richer country exports high quality in the two-quality trade equilibrium

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), with $0 < L < H$, suppose that incomes are nonnegative (they are endowments of effective labor), so that $G^R$ and $G^P$ are distribution functions on $[0, \infty)$. Suppose that the countries have the same population, $N^R = N^P = N$, and that the income distribution of $R$ first-order stochastically dominates that of $P$: $G^R(y) \le G^P(y)$ for all $y \ge 0$, with strict inequality for some $y_0 \ge 0$. Suppose also that the trade equilibrium with incomplete specialization exists. For each country $k$ and quality $q$ let

$$d^k_q = N\,\mathbb E^k\Bigl[\frac{(\tilde n^k_q)^{\theta_q - 1}\phi_q(y)}{(\tilde n^k_L)^{\theta_L}\phi_L(y) + (\tilde n^k_H)^{\theta_H}\phi_H(y)}\Bigr]$$

be the domestic sales of a firm of country $k$, so that each of its varieties sells $\lambda_qd^l_q$ in the other country $l$, and let $X_q = \lambda_qd^P_qn^R_q - \lambda_qd^R_qn^P_q$ be the net exports of quality $q$ from $R$ to $P$.

**Theorem.** $X_H > 0$ and $X_L < 0$: the richer country is a net exporter of the high-quality good and a net importer of the low-quality good.

**Proof.** *Net exports.* The equilibrium conditions say $d^R_q = d^P_q = x_q/(1 + \lambda_q)$, so $X_q = \frac{\lambda_qx_q}{1 + \lambda_q}(n^R_q - n^P_q)$, which by part 3 of the [trade-equilibrium theorem](trade-equilibrium-with-incomplete-specialization.md) has the sign of $\tilde n^R_q - \tilde n^P_q$. It remains to show $\tilde n^R_H > \tilde n^P_H$ and $\tilde n^R_L < \tilde n^P_L$.

*Reduction to one variable.* Write $x'_q = x_q/(1 + \lambda_q)$. As in the proof of the [unique autarky equilibrium](unique-autarky-equilibrium-with-two-qualities.md), applied with $x'_q$ in place of $x_q$, the positive solution in country $k$ is $\tilde n^k_L = t^kN/x'_L$, $\tilde n^k_H = (1 - t^k)N/x'_H$, where $t^k \in (0, 1)$ is the unique zero of $h^k(t) = \mathbb E^k[r(y; t)] - t$, with

$$r(y; t) = \frac{a(t)\phi_L(y)}{a(t)\phi_L(y) + b(t)\phi_H(y)}, \qquad a(t) = \Bigl(\frac{tN}{x'_L}\Bigr)^{\theta_L}, \quad b(t) = \Bigl(\frac{(1 - t)N}{x'_H}\Bigr)^{\theta_H};$$

that proof also shows that $h^k$ is continuous, positive near $0$ and negative near $1$, so by the intermediate value theorem $h^k > 0$ on $(0, t^k)$ and $h^k < 0$ on $(t^k, 1)$. Since $N^R = N^P$, the function $r$ is the same for both countries.

*Comparison.* Fix $t \in (0, 1)$. Since $\phi_H(y)/\phi_L(y) = e^{(H - L)y + \kappa}$ with $\kappa = c_LL - c_HH + \theta_L - \theta_H$, the function $y \mapsto r(y; t) = 1/\bigl(1 + (b/a)e^{(H - L)y + \kappa}\bigr)$ is continuous and strictly decreasing on $[0, \infty)$, with values in $(0, r(0; t)]$ and limit $0$ at $\infty$; let $\psi \colon (0, r(0; t)] \to [0, \infty)$ be its inverse. For a nonnegative income $Y$ and $0 < s \le r(0; t)$, $r(Y; t) \ge s$ exactly when $Y \le \psi(s)$, and no $Y$ has $r(Y; t) > r(0; t)$. By the [layer-cake formula](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md) with exponent $1$,

$$\mathbb E^k[r(y; t)] = \int_0^{r(0; t)}G^k(\psi(s))\,ds.$$

So

$$\mathbb E^R[r(y; t)] - \mathbb E^P[r(y; t)] = \int_0^{r(0; t)}\bigl(G^R(\psi(s)) - G^P(\psi(s))\bigr)\,ds \le 0.$$

Distribution functions are right-continuous, so $G^R < G^P$ on some interval $[y_0, y_0 + \delta)$, and $\psi(s)$ lies in it for all $s$ in the interval $\bigl(r(y_0 + \delta; t), r(y_0; t)\bigr]$ of positive length; hence the inequality is strict, and $h^R(t) < h^P(t)$ for every $t \in (0, 1)$.

*Conclusion.* $h^P(t^R) > h^R(t^R) = 0$, so $t^R \in (0, t^P)$ by the sign pattern of $h^P$. Therefore $\tilde n^R_L = t^RN/x'_L < t^PN/x'_L = \tilde n^P_L$ and $\tilde n^R_H = (1 - t^R)N/x'_H > \tilde n^P_H$.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Layer-cake formula for powers](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, footnote 21 on p. 739 (net exports proportional to $\tilde n^R_q - \tilde n^P_q$), the discussion of first-order stochastic dominance on p. 739, Proposition 2(ii) on p. 740, and the autarky comparative statics of Section III and Appendix B.2. The source compares autarky equilibria by local comparative statics (a marginal first-order shift) and states $G^R(y) < G^P(y)$ for all $y$; the page proves the comparison between the two given distributions, under weak dominance with strict inequality at one income, and assumes the incomplete-specialization equilibrium exists (the source's "trade costs are sufficiently high"). Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
- Parts (i) (a larger country) and (iii) (a mean-preserving spread) of Proposition 2 are not stated here.
