# Two-quality trade with each quality made in one country

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](../income-distribution-and-product-quality/trade-equilibrium-with-incomplete-specialization.md), with populations $N^R, N^P > 0$, income distributions $G^R, G^P$, $0 < L < H$, and $\lambda_q = e^{-t_qq/\theta_q} \in (0, 1]$, suppose that all varieties of quality $H$ are produced in $R$ ($n^P_H = 0$, $n^R_H = n_H$) and all varieties of quality $L$ in $P$ ($n^R_L = 0$, $n^P_L = n_L$). The effective numbers are then $\tilde n^R_H = n_H$, $\tilde n^R_L = \lambda_Ln_L$, $\tilde n^P_H = \lambda_Hn_H$ and $\tilde n^P_L = n_L$. Let

$$\rho^k_L(y) = \frac{(\tilde n^k_L)^{\theta_L}\phi_L(y)}{(\tilde n^k_L)^{\theta_L}\phi_L(y) + (\tilde n^k_H)^{\theta_H}\phi_H(y)}, \qquad \rho^k_H = 1 - \rho^k_L,$$

be the share of consumers with income $y$ in country $k$ who buy quality $L$, resp. $H$. All of country $k$'s purchases of quality $q$ go to the $n_q$ producers of $q$, so a producer of $L$ sells $\bigl(N^P\mathbb E^P[\rho^P_L] + N^R\mathbb E^R[\rho^R_L]\bigr)/n_L$, and a producer of $H$ sells $\bigl(N^R\mathbb E^R[\rho^R_H] + N^P\mathbb E^P[\rho^P_H]\bigr)/n_H$. A *specialized configuration* is a pair $n_L, n_H > 0$ at which both producers break even:

$$N^P\mathbb E^P[\rho^P_L] + N^R\mathbb E^R[\rho^R_L] = n_Lx_L, \qquad N^R\mathbb E^R[\rho^R_H] + N^P\mathbb E^P[\rho^P_H] = n_Hx_H.$$

**Theorem.**

1. Every specialized configuration satisfies $n_Lx_L + n_Hx_H = N^R + N^P$ (19).
2. For given $\lambda_L, \lambda_H$ there is exactly one specialized configuration.
3. If $\lambda_H$ rises (a fall in $t_H$) with $\lambda_L$ fixed, then $n_H$ rises and $n_L$ falls, and in both countries the effective number of high-quality varieties rises and that of low-quality varieties falls. If $\lambda_L$ rises with $\lambda_H$ fixed, then $n_L$ rises and $n_H$ falls, and the effective numbers move the other way.


## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](../income-distribution-and-product-quality/trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section V.B, p. 747 ((19); the effective numbers $\tilde n^R_H = n_H$, $\tilde n^R_L = \lambda_Ln_L$, $\tilde n^P_H = \lambda_Hn_H$, $\tilde n^P_L = n_L$; export sales per firm $(N^P - n_Ld^P_L)/n_H$ and $(N^R - n_Hd^R_H)/n_L$; the effect of a fall in the cost of transporting high-quality goods, and "the consequences of a reduction in the cost of shipping low-quality goods are analogous", pp. 747–748), fn. 29, the market-clearing condition on p. 749, and Appendix D, pp. 760–761 (zero-profit conditions, "the curves must intersect and the LL curve must be steeper at any point of intersection, which implies that the equilibrium is unique", and $d\lambda_H > 0$ gives $\hat n_H > 0$, $\hat n_L < 0$). **Disclosed differences:** (i) the published page prints Appendix D's zero-profit conditions with factors $\lambda_L$ on $N^R\mathbb E^R[\rho^R_L]$ and $\lambda_H$ on $N^P\mathbb E^P[\rho^P_H]$. This page writes the conditions without them because the printed $\lambda$ factors cancel: an imported brand's within-nest share is $\lambda_q/\tilde n^k_q$, with $\tilde n^R_L = \lambda_Ln_L$ and $\tilde n^P_H = \lambda_Hn_H$, so each producer's sales in the importing country are $N^k\mathbb E^k[\rho^k_q]/n_q$. This is consistent with (19), with the export sales on p. 747, and with the market-clearing condition $n_qx_q = \rho^R_qN^R + \rho^P_qN^P$ on p. 749 ($\rho^k_q$ the fraction of country $k$'s consumers buying $q$). (ii) It does not itself check the no-entry conditions for producers of $H$ in $P$ or of $L$ in $R$. (iii) Comparative statics are proved for discrete changes. Read in the published version.
