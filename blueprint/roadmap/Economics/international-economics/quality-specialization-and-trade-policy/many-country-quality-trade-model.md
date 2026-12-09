# Many-country, many-quality version of the quality trade model

This extends the [Fajgelbaum–Grossman–Helpman model](../income-distribution-and-product-quality/nested-logit-quality-model.md) to many countries and qualities.

- **Countries and qualities.** There are $K \ge 2$ countries $k = 1, \dots, K$, each with population $N^k = 1$, and a finite set $Q \subset (0, \infty)$ of quality levels. All countries share the technologies $f_q > 0$, $c_q$ and the tastes $\theta_q \in (0, 1)$ of the model; firms price at mark-up $\theta_q/q$ over delivered cost. Write $\phi_q(y) = e^{(y - c_q)q - \theta_q}$ and $x_q = f_qq/\theta_q$.
- **Incomes.** Country $k$'s income distribution $G^k$ has a density $g^k$ that is positive on $[y_{\min}, \infty)$ and zero below $y_{\min}$; $\mathbb E^k$ is the expectation under $G^k$.
- **Assumption 2 (monotone likelihood ratio).** For $k' > k$ and $y' > y \ge y_{\min}$, $g^{k'}(y')/g^k(y') > g^{k'}(y)/g^k(y)$.
- **Trade costs and effective varieties.** Exporting a unit of quality $q$ to any other country costs $t_q > 0$; put $\lambda_q = e^{-qt_q/\theta_q} \in (0, 1)$. If $n^k_q \ge 0$ varieties of quality $q$ are produced in country $k$, the effective number available in $k$ is

    $$\tilde n^k_q = n^k_q + \lambda_q\sum_{l \ne k}n^l_q. \tag{21}$$

- **Demand.** For a vector $\tilde n = (\tilde n_q)_{q \in Q}$ with positive entries let

    $$G^k_q(\tilde n) = \frac{1}{\tilde n_q}\,\mathbb E^k\Bigl[\frac{\tilde n_q^{\theta_q}\phi_q(y)}{\sum_{\omega \in Q}\tilde n_\omega^{\theta_\omega}\phi_\omega(y)}\Bigr]. \tag{22}$$

    The aggregate demand in $k$ for a local variety of quality $q$ is $d^k_q = G^k_q(\tilde n^k)$, and that for an imported variety is $\lambda_qd^k_q$.

- **Diversified trade equilibrium.** This is a family $(n^k_q)$ with every $n^k_q > 0$ such that each producer breaks even: $d^k_q + \lambda_q\sum_{l \ne k}d^l_q = x_q$ for all $q \in Q$ and all $k$.
- **Net exports.** Country $k'$'s net exports to country $k$ of quality $q$ are $\lambda_qd^k_qn^{k'}_q - \lambda_qd^{k'}_qn^k_q$.

## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](../income-distribution-and-product-quality/nested-logit-quality-model.md)

## Proof depends on

No page: a definition has no proof.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VII, pp. 750–752: equal populations $N^k = 1$, Assumption 2 (p. 750), the shipping costs and $\lambda_q$, the effective variety (21), the demand (22) and its notation $G^k_q(\tilde n^k)$ (p. 751), the break-even conditions of fn. 34 (p. 752), and net exports as in the two-country case (fn. 21, p. 739). The positivity of $g^k$ on $[y_{\min}, \infty)$ is the page's reading of Assumption 2, whose ratios are taken for all $y' > y \ge y_{\min}$; incomes below $y_{\min}$ are taken to have density zero. Read in the published version (extracted text).
