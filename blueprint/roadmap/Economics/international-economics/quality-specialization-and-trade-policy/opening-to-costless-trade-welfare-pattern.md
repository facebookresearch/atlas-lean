# Opening to costless trade: the welfare index changes monotonically in income

In the setting of the [integrated equilibrium of the two-country quality model](integrated-equilibrium.md), fix a country $k$. Let $(n^A_L, n^A_H)$ be its [autarky equilibrium with both segments active](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md) (population $N^k$, distribution $G^k$) and $(\bar n_L, \bar n_H)$ the integrated equilibrium. With costless trade every country's effective numbers are $\bar n_q$. Let

$$v^A(y) = (n^A_H)^{\theta_H}\phi_H(y) + (n^A_L)^{\theta_L}\phi_L(y), \qquad v^{\mathrm{int}}(y) = \bar n_H^{\theta_H}\phi_H(y) + \bar n_L^{\theta_L}\phi_L(y),$$

the autarky and integrated values of the index with which, in the source, the average welfare of consumers with income $y$ in country $k$ increases. Let $\rho^A_q(y) = (n^A_q)^{\theta_q}\phi_q(y)/v^A(y)$, $a = (\bar n_H/n^A_H)^{\theta_H}$ and $b = (\bar n_L/n^A_L)^{\theta_L}$.

**Theorem.**

1. $v^{\mathrm{int}}(y)/v^A(y) = a\rho^A_H(y) + b\rho^A_L(y)$ for every $y$.
2. This ratio is strictly increasing in $y$ if $a > b$, strictly decreasing if $a < b$, and constant if $a = b$. So when $a > b$ the incomes whose index falls (if any) form an interval unbounded below, and when $a < b$ an interval unbounded above.
3. If $a, b \ge 1$, not both equal to $1$, then $v^{\mathrm{int}}(y) > v^A(y)$ for every $y$; if $a, b \le 1$, not both equal to $1$, then $v^{\mathrm{int}}(y) < v^A(y)$ for every $y$.

**Proof.** (1) Divide $v^{\mathrm{int}}$ by $v^A$ term by term. (2) The ratio is $b + (a - b)\rho^A_H(y)$, and $\rho^A_H$ is strictly increasing in $y$ by part 2 of [share of a quality rises with income above the average quality](../income-distribution-and-product-quality/quality-share-rises-with-income.md). (3) The ratio is a convex combination of $a$ and $b$ with weights in $(0, 1)$.

## Depends on

- [Integrated equilibrium of the two-country quality model](integrated-equilibrium.md)
- [Unique autarky equilibrium with two quality levels](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md)

## Proof depends on

- [Share of a quality rises with income above the average quality](../income-distribution-and-product-quality/quality-share-rises-with-income.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section V.A, p. 745 (the impact of trade with zero transport costs on group $y$ in country $k$ "reflects a scale effect and a composition effect"; the composition effect "benefits the high-income groups in country $k$ if the relative number of high-quality varieties in the integrated equilibrium exceeds the relative number of high-quality varieties in the country's autarky equilibrium. Otherwise, the composition effect benefits the low-income groups"). **Disclosed difference:** the page states a derived, discrete criterion for the whole index ratio, the sign of $a - b$ with $a = (\bar n_H/n^A_H)^{\theta_H}$ and $b = (\bar n_L/n^A_L)^{\theta_L}$. The source's criterion compares relative numbers, $\bar n_H/\bar n_L$ against $n^A_H/n^A_L$, for the composition effect of a local decomposition. The two criteria agree when $\theta_H = \theta_L$ but need not agree otherwise. The source's separate scale effect is not stated. Read in the published version.
