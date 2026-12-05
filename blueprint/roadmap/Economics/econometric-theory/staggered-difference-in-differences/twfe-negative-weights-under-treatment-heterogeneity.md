# Negative weights and sign reversal of TWFE under heterogeneous treatment effects

Under parallel trends and staggered adoption, the population static two-way fixed effects estimand is a unit-sum weighted average of cohort-time treatment effects whose weights can be strictly negative, which can give TWFE the opposite sign of every individual treatment effect.

Consider a [staggered-adoption panel](staggered-adoption-panel-and-parallel-trends.md) satisfying no anticipation and parallel trends, with treated cell set $\mathcal{D}_1 = \{(g, t) : g \le t\}$. Let $\bar{D}_g = (T - g + 1) / T$ for finite cohorts $g \in \{2, \dots, T\}$, $\bar{D}_\infty = 0$ for never-treated units, $\bar{D}_t = \mathbb{P}(G_i \le t)$, $\bar{D} = T^{-1} \sum_{t=1}^{T} \bar{D}_t$, and $\tilde{D}_{it} = D_{it} - \bar{D}_{G_i} - \bar{D}_t + \bar{D}$ (so on treated cells, $\tilde{D}_{g, t} = 1 - \bar{D}_g - \bar{D}_t + \bar{D}$). Using the uniform-time convention $\operatorname{Var}(\tilde{D}_{it}) > 0$ (meaning $T \operatorname{Var}(\tilde{D}_{it})$ equals $\mathbb{E}[\sum_t \tilde{D}_{it}^2]$), define the population TWFE estimand

$$
\beta_{\mathrm{TWFE}} = \frac{\mathbb{E}\bigl[\sum_{t=1}^{T} \tilde{D}_{it} Y_{it}\bigr]}{\mathbb{E}\bigl[\sum_{t=1}^{T} \tilde{D}_{it}^2\bigr]}.
$$

**Theorem (de Chaisemartin–D'Haultfœuille 2020; Goodman-Bacon 2021).**

1. **Weighted-sum representation:** The population static TWFE estimand satisfies

    $$
    \beta_{\mathrm{TWFE}} = \sum_{(g, t) \in \mathcal{D}_1} w_{g, t} \operatorname{ATT}(g, t), \qquad \sum_{(g, t) \in \mathcal{D}_1} w_{g, t} = 1,
    $$

    with exact cell weights

    $$
    w_{g, t} = \frac{\mathbb{P}(G_i = g)\, \tilde{D}_{g, t}}{T \operatorname{Var}(\tilde{D}_{it})}.
    $$

2. **Negative-weight pathology:** For any treated cell $(g, t) \in \mathcal{D}_1$ with $\mathbb{P}(G_i = g) > 0$, $w_{g, t} < 0$ if and only if $\bar{D}_g + \bar{D}_t > 1 + \bar{D}$.
3. **Sign reversal:** There exist staggered panels satisfying exact parallel trends in which $\operatorname{ATT}(g, t) > 0$ for every $(g, t) \in \mathcal{D}_1$ yet $\beta_{\mathrm{TWFE}} < 0$ (for example, $T = 3$ with $\mathbb{P}(G = 2) = \mathbb{P}(G = 3) = (1 - \varepsilon)/2$ and $\mathbb{P}(G = \infty) = \varepsilon \in (0, 1/3)$ yields $\tilde{D}_{2, 3} = -1/6 + \varepsilon/2 < 0$, so making $\operatorname{ATT}(2, 3)$ sufficiently large forces $\beta_{\mathrm{TWFE}} < 0$).

**Proof sketch.** Writing $Y_{it} = Y_{it}(\infty) + D_{it} \Delta_{it}$, parallel trends eliminates $\mathbb{E}[\sum_t \tilde{D}_{it} Y_{it}(\infty)] = 0$, leaving

$$
\beta_{\mathrm{TWFE}} = \frac{\mathbb{E}[\sum_{t=1}^{T} \tilde{D}_{it} D_{it} \Delta_{it}]}{\mathbb{E}[\sum_{t=1}^{T} \tilde{D}_{it}^2]} = \sum_{(g, t) \in \mathcal{D}_1} w_{g, t} \operatorname{ATT}(g, t).
$$

Summing $w_{g, t}$ over $\mathcal{D}_1$ equals $\mathbb{E}[\sum_t \tilde{D}_{it} D_{it}]$ divided by $\mathbb{E}[\sum_t \tilde{D}_{it}^2]$, which is $1$. On the $T = 3$ witness, $\bar{D}_2 = 2/3$, $\bar{D}_{t=3} = 1 - \varepsilon$, and $\bar{D} = (1 - \varepsilon)/2$, giving $\tilde{D}_{2, 3} = -1/6 + \varepsilon/2 < 0$ for $\varepsilon < 1/3$.

## Depends on

- [Staggered-adoption panel design and cohort parallel trends](staggered-adoption-panel-and-parallel-trends.md)

## Proof depends on

- [Staggered-adoption panel design and cohort parallel trends](staggered-adoption-panel-and-parallel-trends.md)

## Sources

- Clément de Chaisemartin and Xavier D’Haultfœuille, "Two-Way Fixed Effects Estimators with Heterogeneous Treatment Effects", *American Economic Review* 110(9):2964–2996, 2020, [doi:10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169), Theorem 1 and Corollary 1 (pp. 2969–2973).
- Andrew Goodman-Bacon, "Difference-in-differences with variation in treatment timing", *Journal of Econometrics* 225(2):254–277, 2021, [doi:10.1016/j.jeconom.2021.03.014](https://doi.org/10.1016/j.jeconom.2021.03.014), Section 3 (pp. 260–263).
