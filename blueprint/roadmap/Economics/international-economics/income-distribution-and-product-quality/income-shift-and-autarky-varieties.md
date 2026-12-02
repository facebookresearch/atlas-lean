# Upward shift in incomes and the numbers of varieties in autarky

In the setting of the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), with $0 < L < H$ and fixed population $N > 0$, break-even sales $x_L, x_H > 0$ and functions $\phi_L, \phi_H$, suppose that incomes are nonnegative (they are endowments of effective labor) and let $G$ and $G'$ be two income distributions on $[0, \infty)$ such that $G'$ first-order stochastically dominates $G$: $G'(y) \le G(y)$ for all $y \ge 0$, with strict inequality for some $y_0 \ge 0$. Let $(n_L, n_H)$ and $(n'_L, n'_H)$ be the autarky equilibria with both segments active under $G$ and under $G'$.

**Theorem.** $n'_H > n_H$ and $n'_L < n_L$, while $x_Ln'_L + x_Hn'_H = x_Ln_L + x_Hn_H = N$.

**Proof.** *Reduction.* By the proof of the [unique autarky equilibrium](unique-autarky-equilibrium-with-two-qualities.md), $n_L = tN/x_L$, $n_H = (1 - t)N/x_H$ and $n'_L = t'N/x_L$, $n'_H = (1 - t')N/x_H$, where $t$ and $t'$ are the unique zeros in $(0, 1)$ of $h(s) = \mathbb E_G[r(y; s)] - s$ and $h'(s) = \mathbb E_{G'}[r(y; s)] - s$, with the same function

$$r(y; s) = \frac{a(s)\phi_L(y)}{a(s)\phi_L(y) + b(s)\phi_H(y)}, \qquad a(s) = \Bigl(\frac{sN}{x_L}\Bigr)^{\theta_L}, \quad b(s) = \Bigl(\frac{(1 - s)N}{x_H}\Bigr)^{\theta_H},$$

because $N$ and the $x_q$ are the same; that proof also shows that $h$ is continuous, positive near $0$ and negative near $1$, so by the intermediate value theorem $h > 0$ on $(0, t)$ and $h < 0$ on $(t, 1)$. In particular $x_Ln_L + x_Hn_H = N = x_Ln'_L + x_Hn'_H$.

*Comparison.* Fix $s \in (0, 1)$. Since $\phi_H(y)/\phi_L(y) = e^{(H - L)y + \kappa}$ with $\kappa = c_LL - c_HH + \theta_L - \theta_H$, the function $y \mapsto r(y; s) = 1/\bigl(1 + (b/a)e^{(H - L)y + \kappa}\bigr)$ is continuous and strictly decreasing on $[0, \infty)$, with values in $(0, r(0; s)]$ and limit $0$ at $\infty$; let $\psi \colon (0, r(0; s)] \to [0, \infty)$ be its inverse. For a nonnegative income $Y$ and $0 < c \le r(0; s)$, $r(Y; s) \ge c$ exactly when $Y \le \psi(c)$, and no $Y$ has $r(Y; s) > r(0; s)$. By the [layer-cake formula](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md) with exponent $1$,

$$\mathbb E_{G'}[r(y; s)] - \mathbb E_G[r(y; s)] = \int_0^{r(0; s)}\bigl(G'(\psi(c)) - G(\psi(c))\bigr)\,dc \le 0.$$

Distribution functions are right-continuous, so $G' < G$ on some interval $[y_0, y_0 + \delta)$, and $\psi(c)$ lies in it for all $c$ in the interval $\bigl(r(y_0 + \delta; s), r(y_0; s)\bigr]$ of positive length; hence the inequality is strict, and $h'(s) < h(s)$ for every $s \in (0, 1)$.

*Conclusion.* $h(t') > h'(t') = 0$, so $t' \in (0, t)$ by the sign pattern of $h$. Therefore $n'_L = t'N/x_L < tN/x_L = n_L$ and $n'_H = (1 - t')N/x_H > (1 - t)N/x_H = n_H$.

## Depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Layer-cake formula for powers](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section III, p. 733 (an upward shift of the income distribution in the sense of first-order stochastic dominance gives $\hat n_H > 0 > \hat n_L$), with the argument in Appendix B.2, p. 759 (the LL curve shifts left and the HH curve right), and p. 735 (the shift changes the composition "without changing the output-weighted number of products"). The source states a local comparative static for a first-order shift; the page proves the comparison between two given distributions, under weak dominance with strict inequality at one income. The argument is the one used for the trade equilibrium in [richer country exports high quality in the two-quality trade equilibrium](richer-country-exports-high-quality.md), specialized to autarky. Read in the published version.
