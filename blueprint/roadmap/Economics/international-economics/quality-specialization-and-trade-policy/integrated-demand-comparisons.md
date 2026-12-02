# National demands at the integrated equilibrium: size and income comparisons

In the setting of the [integrated equilibrium of the two-country quality model](integrated-equilibrium.md), let $\bar d^k_q$ be the national demands (18) at the integrated equilibrium $(\bar n_L, \bar n_H)$.

**Theorem.**

1. If $G^R = G^P$ and $N^R > N^P$, then $\bar d^R_q > \bar d^P_q$ for $q = L, H$.
2. Suppose incomes are nonnegative, $N^R = N^P$, and $G^R$ first-order stochastically dominates $G^P$: $G^R(y) \le G^P(y)$ for all $y \ge 0$, with strict inequality for some $y_0 \ge 0$. Then $\bar d^R_H > \bar d^P_H$ and $\bar d^R_L < \bar d^P_L$.

**Proof.** By (18), $\bar d^k_q = (N^k/\bar n_q)\,\mathbb E^k[\bar\rho_q(y)]$, where

$$\bar\rho_q(y) = \bar n_q^{\theta_q}\phi_q(y)/(\bar n_L^{\theta_L}\phi_L(y) + \bar n_H^{\theta_H}\phi_H(y)) \in (0, 1)$$

is the same function of $y$ for both countries.

(1) With $G^R = G^P$ the expectations coincide, so $\bar d^R_q/\bar d^P_q = N^R/N^P > 1$.

(2)

$$\bar\rho_L(y) = 1/(1 + (\bar n_H^{\theta_H}/\bar n_L^{\theta_L})e^{(H - L)y + \kappa}),$$

with $\kappa = c_LL - c_HH + \theta_L - \theta_H$, is continuous and strictly decreasing in $y$, with limit $0$ at $\infty$. The argument in the proof of [upward shift in incomes and the numbers of varieties in autarky](../income-distribution-and-product-quality/income-shift-and-autarky-varieties.md) (the layer-cake formula with exponent $1$, and right-continuity of distribution functions for strictness) applies to it verbatim and gives $\mathbb E^R[\bar\rho_L] < \mathbb E^P[\bar\rho_L]$. Hence $\bar d^R_L < \bar d^P_L$, and since $\bar\rho_H = 1 - \bar\rho_L$, $\mathbb E^R[\bar\rho_H] > \mathbb E^P[\bar\rho_H]$ and $\bar d^R_H > \bar d^P_H$.

## Depends on

- [Integrated equilibrium of the two-country quality model](integrated-equilibrium.md)

## Proof depends on

- [Upward shift in incomes and the numbers of varieties in autarky](../income-distribution-and-product-quality/income-shift-and-autarky-varieties.md)
- [Layer-cake formula for powers](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section V.B, p. 746 (with the same income distribution and $N^R > N^P$, "by (18), $\bar d^R_H > \bar d^P_H$ and $\bar d^R_L > \bar d^P_L$"; with equal sizes and first-order dominance, $\bar d^R_H > \bar d^P_H$ and $\bar d^R_L < \bar d^P_L$), used for Corollary 1 on p. 747. The page proves these comparisons; the source's Corollary 1 states $G^R(y) < G^P(y)$ for all $y$, and the page uses weak dominance with strict inequality at one income. Read in the published version.
