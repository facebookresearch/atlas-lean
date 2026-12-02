# Two-quality trade with each quality made in one country

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](../income-distribution-and-product-quality/trade-equilibrium-with-incomplete-specialization.md), with populations $N^R, N^P > 0$, income distributions $G^R, G^P$, $0 < L < H$, and $\lambda_q = e^{-t_qq/\theta_q} \in (0, 1]$, suppose that all varieties of quality $H$ are produced in $R$ ($n^P_H = 0$, $n^R_H = n_H$) and all varieties of quality $L$ in $P$ ($n^R_L = 0$, $n^P_L = n_L$). The effective numbers are then $\tilde n^R_H = n_H$, $\tilde n^R_L = \lambda_Ln_L$, $\tilde n^P_H = \lambda_Hn_H$ and $\tilde n^P_L = n_L$. Let

$$\rho^k_L(y) = \frac{(\tilde n^k_L)^{\theta_L}\phi_L(y)}{(\tilde n^k_L)^{\theta_L}\phi_L(y) + (\tilde n^k_H)^{\theta_H}\phi_H(y)}, \qquad \rho^k_H = 1 - \rho^k_L,$$

be the share of consumers with income $y$ in country $k$ who buy quality $L$, resp. $H$. All of country $k$'s purchases of quality $q$ go to the $n_q$ producers of $q$, so a producer of $L$ sells $\bigl(N^P\mathbb E^P[\rho^P_L] + N^R\mathbb E^R[\rho^R_L]\bigr)/n_L$, and a producer of $H$ sells $\bigl(N^R\mathbb E^R[\rho^R_H] + N^P\mathbb E^P[\rho^P_H]\bigr)/n_H$. A *specialized configuration* is a pair $n_L, n_H > 0$ at which both producers break even:

$$N^P\mathbb E^P[\rho^P_L] + N^R\mathbb E^R[\rho^R_L] = n_Lx_L, \qquad N^R\mathbb E^R[\rho^R_H] + N^P\mathbb E^P[\rho^P_H] = n_Hx_H.$$

**Theorem.**

1. Every specialized configuration satisfies $n_Lx_L + n_Hx_H = N^R + N^P$ (19).
2. For given $\lambda_L, \lambda_H$ there is exactly one specialized configuration.
3. If $\lambda_H$ rises (a fall in $t_H$) with $\lambda_L$ fixed, then $n_H$ rises and $n_L$ falls, and in both countries the effective number of high-quality varieties rises and that of low-quality varieties falls. If $\lambda_L$ rises with $\lambda_H$ fixed, then $n_L$ rises and $n_H$ falls, and the effective numbers move the other way.

**Proof.** (1) Add the two conditions and use $\rho^k_L + \rho^k_H = 1$.

(2) Put $N = N^R + N^P$, $w_k = N^k/N$, $n_L = sN/x_L$ and $n_H = (1 - s)N/x_H$ with $s \in (0, 1)$. By (1) the configurations are exactly the zeros in $(0, 1)$ of $h(s) = w_P\mathbb E^P[\rho^P_L] + w_R\mathbb E^R[\rho^R_L] - s$, since on the line of (1) the second condition follows from the first. Here $\rho^k_L = 1/(1 + \beta_k(s)\psi(y))$ with $\psi = \phi_H/\phi_L > 0$, $\beta_P(s) = (\lambda_H(1 - s)N/x_H)^{\theta_H}/(sN/x_L)^{\theta_L}$ and $\beta_R(s) = ((1 - s)N/x_H)^{\theta_H}/(\lambda_LsN/x_L)^{\theta_L}$. As in the proof of the [unique autarky equilibrium](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md),

$$\partial\rho^k_L/\partial s = \rho^k_L\rho^k_H(\theta_L/s + \theta_H/(1 - s)),$$

bounded uniformly in $y$ on compact subintervals, so by the mean value theorem and dominated convergence $h$ is continuously differentiable with

$$h'(s) = (\theta_L/s + \theta_H/(1 - s))\sum_kw_k\mathbb E^k[\rho^k_L\rho^k_H] - 1.$$

*Existence.* For $s \le 1/2$, each $\rho^k_L(y)/s^{\theta_L}$ is bounded below by a positive function of $y$ that does not depend on $s$: the numerator is at least $s^{\theta_L}(\lambda_LN/x_L)^{\theta_L}\phi_L$ and the denominator at most $(N/(2x_L))^{\theta_L}\phi_L + (N/x_H)^{\theta_H}\phi_H$, using $\lambda_q \le 1$. So $\sum_kw_k\mathbb E^k[\rho^k_L]/s \ge s^{\theta_L - 1}\gamma$ with $\gamma > 0$, which tends to $\infty$ as $s \to 0^+$ because $\theta_L < 1$; hence $h > 0$ near $0$. Symmetrically, $h(s) = (1 - s) - \sum_kw_k\mathbb E^k[\rho^k_H] < 0$ near $1$. By the intermediate value theorem $h$ has a zero.

*Uniqueness.* At a zero $s$, put $\mu_k = \mathbb E^k[\rho^k_L]$, so that $\sum_kw_k\mu_k = s$. Then

$$\mathbb E^k[\rho^k_L\rho^k_H] = \mu_k - \mathbb E^k[(\rho^k_L)^2] \le \mu_k(1 - \mu_k),$$

and since $u \mapsto u(1 - u)$ is concave, $\sum_kw_k\mu_k(1 - \mu_k) \le s(1 - s)$ (the difference is $\sum_kw_k(\mu_k - s)^2 \ge 0$). Hence $h'(s) \le \theta_L(1 - s) + \theta_Hs - 1 < 0$. As in the autarky proof, a continuously differentiable function whose zeros all have negative derivative has at most one zero (between two consecutive zeros it would change sign twice, forcing a third zero between them by the intermediate value theorem).

(3) $\beta_P$ is increasing in $\lambda_H$ and does not involve $\lambda_L$; $\beta_R$ is decreasing in $\lambda_L$ and does not involve $\lambda_H$. If $\lambda_H$ rises, $\rho^P_L$ falls at every $(s, y)$, so the new $h$ is strictly below the old one; at the old zero $s^*$ the new $h$ is negative, and since $h > 0$ before its zero and $< 0$ after it (as in the autarky proof), the new zero is smaller. So $n_L = sN/x_L$ falls and $n_H = (1 - s)N/x_H$ rises; then $\tilde n^R_H = n_H$ and $\tilde n^P_H = \lambda_Hn_H$ rise, and $\tilde n^R_L = \lambda_Ln_L$ and $\tilde n^P_L = n_L$ fall. If $\lambda_L$ rises, $\rho^R_L$ rises, $h$ moves strictly up, and the zero increases: $n_L$ rises and $n_H$ falls, so $\tilde n^R_H$ and $\tilde n^P_H$ fall and $\tilde n^P_L$ rises; also $\tilde n^R_L = \lambda_Ln_L$ rises, since both factors rise.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](../income-distribution-and-product-quality/trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section V.B, p. 747 ((19); the effective numbers $\tilde n^R_H = n_H$, $\tilde n^R_L = \lambda_Ln_L$, $\tilde n^P_H = \lambda_Hn_H$, $\tilde n^P_L = n_L$; export sales per firm $(N^P - n_Ld^P_L)/n_H$ and $(N^R - n_Hd^R_H)/n_L$; the effect of a fall in the cost of transporting high-quality goods, and "the consequences of a reduction in the cost of shipping low-quality goods are analogous", pp. 747–748), fn. 29, the market-clearing condition on p. 749, and Appendix D, pp. 760–761 (zero-profit conditions, "the curves must intersect and the LL curve must be steeper at any point of intersection, which implies that the equilibrium is unique", and $d\lambda_H > 0$ gives $\hat n_H > 0$, $\hat n_L < 0$). **Disclosed differences:** (i) the published page prints Appendix D's zero-profit conditions with factors $\lambda_L$ on $N^R\mathbb E^R[\rho^R_L]$ and $\lambda_H$ on $N^P\mathbb E^P[\rho^P_H]$. This page writes the conditions without them because the printed $\lambda$ factors cancel: an imported brand's within-nest share is $\lambda_q/\tilde n^k_q$, with $\tilde n^R_L = \lambda_Ln_L$ and $\tilde n^P_H = \lambda_Hn_H$, so each producer's sales in the importing country are $N^k\mathbb E^k[\rho^k_q]/n_q$. This is consistent with (19), with the export sales on p. 747, and with the market-clearing condition $n_qx_q = \rho^R_qN^R + \rho^P_qN^P$ on p. 749 ($\rho^k_q$ the fraction of country $k$'s consumers buying $q$). (ii) The page proves existence and uniqueness of the zero-profit configuration. It does not itself check the no-entry conditions for producers of $H$ in $P$ or of $L$ in $R$. [Single-location configurations are trade equilibria near zero trade costs](single-location-configurations-near-zero-trade-costs.md) shows that they hold for small positive trade costs when $\bar d^R_H > \bar d^P_H$ and $\bar d^P_L > \bar d^R_L$; for general trade costs they are not checked. (iii) Comparative statics are proved for discrete changes. Read in the published version.
