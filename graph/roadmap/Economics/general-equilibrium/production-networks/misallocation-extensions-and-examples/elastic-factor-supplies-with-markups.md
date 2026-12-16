# Elastic factor supplies with markups

In a [production network with markups](../productivity-and-misallocation/production-network-with-markups.md), let the supply of factor $f$ be $G_f(w_f Y, Y)$, where $w_f Y$ is its real wage in units of the GDP deflator and $Y$ is real income. Write $\zeta_f = \partial \log G_f/\partial \log(w_f Y)$ and $\gamma_f = -\partial \log G_f/\partial \log Y$.

**Theorem.** With

$$\varrho = \bigl(\sum_f \tilde\Lambda_f\, \frac{1 + \gamma_f}{1 + \zeta_f}\bigr)^{-1},$$

for every producer $k$,

$$\frac{d\log Y}{d\log A_k} = \varrho\Bigl(\tilde\lambda_k - \sum_f \frac{\tilde\Lambda_f}{1 + \zeta_f}\,\frac{d\log\Lambda_f}{d\log A_k}\Bigr), \qquad \frac{d\log Y}{d\log \mu_k} = \varrho\Bigl(-\tilde\lambda_k - \sum_f \frac{\tilde\Lambda_f}{1 + \zeta_f}\,\frac{d\log\Lambda_f}{d\log \mu_k}\Bigr).$$

In particular, with one factor and $G_L = Y^{-\nu}(wY)^{\nu}$,

$$d\log Y/d\log A_k = \tilde\lambda_k - \frac{1}{1+\nu}\, d\log\Lambda_L/d\log A_k.$$

## Depends on

- [Production network with markups](../productivity-and-misallocation/production-network-with-markups.md)

## Proof depends on

- [Distortion-adjusted Solow residual](../productivity-and-misallocation/distortion-adjusted-solow-residual.md)

## Proof sketch

A proof must combine the distortion-adjusted Solow residual, which gives $d\log Y = \tilde\Lambda^{\top} d\log L + \ldots$, with the log-linearized factor supplies $d\log L_f = \zeta_f(d\log w_f + d\log Y) - \gamma_f\, d\log Y$ and factor income $w_f L_f = \Lambda_f$ in the nominal-GDP numeraire. Solving the resulting linear equation for $d\log Y$ gives $\varrho$. The factor weight is $\tilde\Lambda_f/(1 + \zeta_f)$, as in the single-factor case of the source's footnote 13.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix I.2 (elastic factor supplies), equations (84)–(85) and footnote 13. Locators are to NBER Working Paper 24007, revised October 2020. Pages 85–86.
