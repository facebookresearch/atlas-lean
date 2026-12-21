# A tariff with rebated revenue shifts variety toward high quality

In the setting of [two-quality trade with each quality made in one country](specialized-trade-configuration.md), let transport be costless ($\lambda_L = \lambda_H = 1$), with all high-quality varieties produced in $R$ and all low-quality varieties produced in $P$. Country $R$ levies a specific tariff $T > 0$ per unit of imports (so only on low-quality goods) and rebates the revenue as an equal lump sum $r$ per resident. Firms keep the mark-up $\theta_q/q$ over delivered cost, so the price of an imported low-quality variety in $R$ rises by $T$. By the nested-logit demand of the model, the share of residents of $R$ with income $y$ who buy quality $L$, at numbers $n_L, n_H > 0$, is

$$\rho^R_L(y; r) = \frac{n_L^{\theta_L}\phi_L(y)e^{(r - T)L}}{n_L^{\theta_L}\phi_L(y)e^{(r - T)L} + n_H^{\theta_H}\phi_H(y)e^{rH}}, \qquad \rho^R_H = 1 - \rho^R_L,$$

while in $P$ the shares $\rho^P_q$ are the untaxed ones,

$$\rho^P_L = n_L^{\theta_L}\phi_L/(n_L^{\theta_L}\phi_L + n_H^{\theta_H}\phi_H).$$

The rebate balances the budget: tariff revenue per resident is $T$ times imports per resident, so

$$r = T\,\mathbb E^R[\rho^R_L(y; r)]. \tag{R}$$

A *tariff equilibrium* is a triple $(n_L, n_H, r)$ with $n_L, n_H > 0$ satisfying (R) and the break-even conditions

$$N^P\mathbb E^P[\rho^P_L] + N^R\mathbb E^R[\rho^R_L(\cdot; r)] = n_Lx_L$$

and

$$N^R\mathbb E^R[\rho^R_H(\cdot; r)] + N^P\mathbb E^P[\rho^P_H] = n_Hx_H.$$

Let $(\bar n_L, \bar n_H)$ be the [integrated equilibrium](integrated-equilibrium.md).

**Theorem.**

1. For given $n_L, n_H > 0$, every solution $r$ of (R) satisfies $0 < r < T$.
2. At given $n_L, n_H$ and any solution $r$ of (R), $\rho^R_L(y; r)$ is strictly smaller, at every income $y$, than the untaxed share $n_L^{\theta_L}$ $\phi_L(y)/(n_L^{\theta_L}\phi_L(y) + n_H^{\theta_H}\phi_H(y))$: the tariff with rebate shifts demand in $R$ from low-quality to high-quality goods.
3. Every tariff equilibrium has $n_Lx_L + n_Hx_H = N^R + N^P$, $n_H > \bar n_H$ and $n_L < \bar n_L$.


## Depends on

- [Two-quality trade with each quality made in one country](specialized-trade-configuration.md)
- [Integrated equilibrium of the two-country quality model](integrated-equilibrium.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VI, p. 748 and fn. 30: a specific tariff (the source writes $t$) in $R$ with equal per-capita redistribution, "$r = tn_Ld^R_L/N^R$", the tariff-ridden demands $d^R_L$ and $d^R_H$, "$r = tr^R_L > 0$ whereas $r - t = -t(1 - r^R_L) < 0$, so the tariff-cum-redistribution shifts demand in $R$ from low-quality goods to high-quality goods, for given numbers of each type of product. Consequently, the tariff induces entry of firms producing high-quality goods in $R$ and exit by firms producing low-quality goods in $P$"; market clearing and (19), p. 749. **Disclosed differences:** the source places the tariff in a setting with transport costs "positive but close to zero"; the page takes them equal to zero, so the free-trade benchmark is the integrated equilibrium. This page does not state that (R) has a solution or that a tariff equilibrium exists or is unique. The welfare results (20) are not stated. Read in the published version (extracted text).
