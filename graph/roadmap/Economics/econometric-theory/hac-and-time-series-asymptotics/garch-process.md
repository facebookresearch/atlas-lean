# GARCH process

Let $\{z_t\}_{t \in \mathbb{Z}}$ be independent and identically distributed real random variables with $\mathbb{E}[z_t] = 0$ and $\mathbb{E}[z_t^2] = 1$, let $p \ge 0$ and $q \ge 1$ be integers, and let $\omega \gt 0$, $\alpha_1, \dots, \alpha_q \ge 0$ and $\beta_1, \dots, \beta_p \ge 0$. A **$\mathrm{GARCH}(p,q)$ process** with innovations $\{z_t\}$ is a pair of real sequences $\{\varepsilon_t\}_{t \in \mathbb{Z}}$ and $\{\sigma_t\}_{t \in \mathbb{Z}}$ with $\sigma_t \ge 0$ satisfying, for every $t$,

$$
\varepsilon_t = \sigma_t z_t, \qquad \sigma_t^2 = \omega + \sum_{i=1}^{q} \alpha_i \varepsilon_{t-i}^2 + \sum_{j=1}^{p} \beta_j \sigma_{t-j}^2 .
$$

The case $p = 0$ is the **$\mathrm{ARCH}(q)$ process**. A solution is **nonanticipative** when each $\varepsilon_t$ is a measurable function of $(z_s)_{s \le t}$. Write $A(1) = \sum_{i=1}^{q} \alpha_i$ and $B(1) = \sum_{j=1}^{p} \beta_j$.

## Depends on

None.

## Sources

- Robert F. Engle, "Autoregressive Conditional Heteroscedasticity with Estimates of the Variance of United Kingdom Inflation", *Econometrica* 50(4):987–1007, 1982, [doi:10.2307/1912773](https://doi.org/10.2307/1912773).
- Tim Bollerslev, "Generalized autoregressive conditional heteroskedasticity", *Journal of Econometrics* 31(3):307–327, 1986, [doi:10.1016/0304-4076(86)90063-1](https://doi.org/10.1016/0304-4076(86)90063-1).
