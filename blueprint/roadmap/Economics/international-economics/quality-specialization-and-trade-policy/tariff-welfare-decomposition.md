# Welfare effect of a small tariff: composition and redistribution terms

In the setting of [a tariff with rebated revenue shifts variety toward high quality](tariff-with-revenue-rebate.md) (costless transport, $H$ produced in $R$, $L$ in $P$, a specific tariff $T$ in $R$ with lump-sum rebate $r$), *assume*, as this page's hypothesis, a path of tariff equilibria $T \mapsto (n_L(T), n_H(T), r(T))$ on $[0, T_0)$. At $T = 0$ it is the [integrated equilibrium](integrated-equilibrium.md) $(\bar n_L, \bar n_H)$ with $r(0) = 0$, and $n_L$ and $n_H$ have right derivatives at $0$, written $\dot n_q = d\ln n_q/dT$ at $T = 0^+$. Let

$$v^R(y; T) = n_H^{\theta_H}\phi_H(y)e^{rH} + n_L^{\theta_L}\phi_L(y)e^{(r - T)L},$$

the index with which, in the source, the average welfare of consumers with income $y$ in $R$ increases. At $T = 0$ let $\rho_q(y)$ be the share of consumers with income $y$ buying $q$ (the same in both countries), $r^R_q = \mathbb E^R[\rho_q]$ the fraction of $R$'s consumers buying $q$, and $\bar r_q = \bar n_qx_q/(N^R + N^P)$ the fraction of all consumers worldwide.

**Theorem.**

1. $r$ has right derivative $r^R_L$ at $0$.
2. For every income $y$, the right derivative of $\ln v^R(y; T)$ at $T = 0$ is

    $$\bar r_H\bar r_L\Bigl[\theta_H\frac{\rho_H(y)}{\bar r_H} - \theta_L\frac{\rho_L(y)}{\bar r_L}\Bigr](\dot n_H - \dot n_L) + r^R_Hr^R_L\Bigl[H\frac{\rho_H(y)}{r^R_H} - L\frac{\rho_L(y)}{r^R_L}\Bigr]. \tag{20}$$

3. $\dot n_H \ge 0 \ge \dot n_L$. Under Assumption 1 ($\theta_L < \theta_H$), the first (composition) term is $\ge 0$ at every income with $\rho_H(y) > \bar r_H$, and $> 0$ there if moreover $\dot n_H > \dot n_L$.
4. The second (redistribution) term is positive at an income $y$ if and only if $H\rho_H(y)/r^R_H > L\rho_L(y)/r^R_L$.

**Proof.** (1) By the rebate condition $r(T) = T\,\mathbb E^R[\rho^R_L(y; r(T))]$ with $0 < r(T) < T$ for $T > 0$. The integrand is continuous in $(n_L, n_H, r, T)$ with values in $(0, 1)$, the $n_q$ are continuous at $0$, and $r(T) \to 0$. So by dominated convergence $r(T)/T \to \mathbb E^R[\rho_L] = r^R_L$.

(2) Differentiating $\ln v^R$ term by term gives $\sum_q\rho_q(y)\theta_q\dot n_q + \rho_H(y)Hr'(0) + \rho_L(y)L(r'(0) - 1)$. By (1) the last two terms equal $H\rho_Hr^R_L - L\rho_Lr^R_H = r^R_Hr^R_L(H\rho_H/r^R_H - L\rho_L/r^R_L)$. Along the path, $n_Lx_L + n_Hx_H = N^R + N^P$ (part 3 of the tariff page), so $\bar r_L\dot n_L + \bar r_H\dot n_H = 0$. As in part 2 of [scale and composition decomposition of the welfare index](../income-distribution-and-product-quality/welfare-index-decomposition.md) with $S = 0$, the first sum equals the composition term.

(3) By part 3 of the tariff page, $n_H(T) > \bar n_H$ and $n_L(T) < \bar n_L$ for $T > 0$, so the right derivatives satisfy $\dot n_H \ge 0 \ge \dot n_L$. If $\rho_H(y) > \bar r_H$, then $\rho_L(y) < \bar r_L$, so $\theta_H\rho_H(y)/\bar r_H > \theta_H > \theta_L > \theta_L\rho_L(y)/\bar r_L$, and the bracket is positive.

(4) $r^R_Hr^R_L > 0$.

## Depends on

- [A tariff with rebated revenue shifts variety toward high quality](tariff-with-revenue-rebate.md)
- [Integrated equilibrium of the two-country quality model](integrated-equilibrium.md)

## Proof depends on

- [A tariff with rebated revenue shifts variety toward high quality](tariff-with-revenue-rebate.md)
- [Scale and composition decomposition of the welfare index](../income-distribution-and-product-quality/welfare-index-decomposition.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VI, the index $v^R(y)$ and (20) on p. 749, with the composition and redistribution effects discussed on pp. 749–750 (the composition effect benefits the richest group, who have $\rho^R_H(y_{\max}) > \bar\rho_H$; the redistribution effect benefits the poorest when $[\rho^R_H(y_{\min})/\rho^R_H]H > [\rho^R_L(y_{\min})/\rho^R_L]L$). **Derived and restricted:** this page states the existence and right-differentiability of the equilibrium path explicitly as hypotheses; the published text differentiates "at $t = 0$". Part 3 gives only weak signs for $\dot n_q$, from the discrete comparison of the tariff page. The page states the sign conditions per income rather than for the source's groups at $y_{\max}$ and $y_{\min}$, and the source's possibility claims ("may well lose", "might also benefit the poor") are not stated. The tariff is written $T$ here ($t$ in the source). Read in the published version.
