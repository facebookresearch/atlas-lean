# Welfare effect of a small tariff: composition and redistribution terms

In the setting of [a tariff with rebated revenue shifts variety toward high quality](tariff-with-revenue-rebate.md) (costless transport, $H$ produced in $R$, $L$ in $P$, a specific tariff $T$ in $R$ with lump-sum rebate $r$), *assume*, as this page's hypothesis, a path of tariff equilibria $T \mapsto (n_L(T), n_H(T), r(T))$ on $[0, T_0)$. At $T = 0$ it is the [integrated equilibrium](integrated-equilibrium.md) $(\bar n_L, \bar n_H)$ with $r(0) = 0$, and $n_L$ and $n_H$ have right derivatives at $0$, written $\dot n_q = d\ln n_q/dT$ at $T = 0^+$. Let

$$v^R(y; T) = n_H^{\theta_H}\phi_H(y)e^{rH} + n_L^{\theta_L}\phi_L(y)e^{(r - T)L},$$

the index with which, in the source, the average welfare of consumers with income $y$ in $R$ increases. At $T = 0$ let $\rho_q(y)$ be the share of consumers with income $y$ buying $q$ (the same in both countries), $r^R_q = \mathbb E^R[\rho_q]$ the fraction of $R$'s consumers buying $q$, and $\bar r_q = \bar n_qx_q/(N^R + N^P)$ the fraction of all consumers worldwide.

**Theorem.**

1. $r$ has right derivative $r^R_L$ at $0$.
2. For every income $y$, the right derivative of $\ln v^R(y; T)$ at $T = 0$ is

    $$\bar r_H\bar r_L\Bigl[\theta_H\frac{\rho_H(y)}{\bar r_H} - \theta_L\frac{\rho_L(y)}{\bar r_L}\Bigr](\dot n_H - \dot n_L) + r^R_Hr^R_L\Bigl[H\frac{\rho_H(y)}{r^R_H} - L\frac{\rho_L(y)}{r^R_L}\Bigr]. \tag{20}$$

3. The second (redistribution) term is positive at an income $y$ if and only if $H\rho_H(y)/r^R_H > L\rho_L(y)/r^R_L$.


## Depends on

- [A tariff with rebated revenue shifts variety toward high quality](tariff-with-revenue-rebate.md)
- [Integrated equilibrium of the two-country quality model](integrated-equilibrium.md)

## Proof depends on

- [A tariff with rebated revenue shifts variety toward high quality](tariff-with-revenue-rebate.md)
- [Scale and composition decomposition of the welfare index](../income-distribution-and-product-quality/welfare-index-decomposition.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VI, the index $v^R(y)$ and (20) on p. 749, with the composition and redistribution effects discussed on pp. 749–750 (the composition effect benefits the richest group, who have $\rho^R_H(y_{\max}) > \bar\rho_H$; the redistribution effect benefits the poorest when $[\rho^R_H(y_{\min})/\rho^R_H]H > [\rho^R_L(y_{\min})/\rho^R_L]L$). **Derived and restricted:** this page states the existence and right-differentiability of the equilibrium path explicitly as hypotheses; the published text differentiates "at $t = 0$". The page states the sign conditions per income rather than for the source's groups at $y_{\max}$ and $y_{\min}$, and the source's possibility claims ("may well lose", "might also benefit the poor") are not stated. The tariff is written $T$ here ($t$ in the source). Read in the published version.
