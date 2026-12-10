# Second-order network centrality with multiple factors

Consider a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md), with steady-state sales shares $\lambda_k$, factor income shares $\Lambda_f$, input-output matrix $\Omega$ and Leontief inverse $\Psi$.

**Theorem.** At the steady state, for all producers $i, j$,

$$\frac{\partial \lambda_i}{\partial \log A_j} = \sum_{k=0}^{N} (\theta_k - 1)\lambda_k \operatorname{Cov}_{\Omega^{(k)}}\bigl(\Psi_{(j)}, \Psi_{(i)}\bigr) - \sum_{k=0}^{N} (\theta_k - 1)\lambda_k \operatorname{Cov}_{\Omega^{(k)}}\Bigl(\sum_{f} \Psi_{(f)}\, \frac{\partial \log \Lambda_f}{\partial \log A_j},\ \Psi_{(i)}\Bigr),$$

and this is $\partial^2 \log Y/(\partial \log A_j\, \partial \log A_i)$. The vector of factor-share responses solves the linear system

$$\frac{\partial \log \Lambda}{\partial \log A_j} = \Gamma\, \frac{\partial \log \Lambda}{\partial \log A_j} + \delta^{(j)},$$

with

- the entries of $\Gamma$ given by

    $$\Gamma_{fg} = -\frac{1}{\Lambda_f} \sum_k (\theta_k - 1)\lambda_k \operatorname{Cov}_{\Omega^{(k)}}(\Psi_{(f)}, \Psi_{(g)});$$

- the entries of $\delta^{(j)}$ given by

    $$\delta^{(j)}_f = \frac{1}{\Lambda_f} \sum_k (\theta_k - 1)\lambda_k \operatorname{Cov}_{\Omega^{(k)}}(\Psi_{(j)}, \Psi_{(f)}).$$

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

- [Second-order network centrality](second-order-network-centrality.md)

## Proof sketch

A proof must extend the argument of [second-order network centrality](second-order-network-centrality.md) to several factors, whose relative wages now respond to shocks:

- derive the price responses with factor prices endogenous;
- derive the factor-share fixed point;
- state when $I - \Gamma$ is invertible, so that the system determines the factor-share responses.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4.2, Proposition 9 and equations (14)–(16). Locators are to NBER Working Paper 23145, revised September 2018, pp. 31–32.
