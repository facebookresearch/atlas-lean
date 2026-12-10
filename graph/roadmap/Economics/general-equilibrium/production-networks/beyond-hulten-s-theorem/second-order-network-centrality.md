# Second-order network centrality

Consider a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) with a single factor, with steady-state sales shares $\lambda_k$, input-output matrix $\Omega$ and Leontief inverse $\Psi$.

**Theorem.** At the steady state, for all producers $i, j$,

$$\frac{\partial^2 \log Y}{\partial \log A_j\, \partial \log A_i} = \frac{\partial \lambda_i}{\partial \log A_j} = \sum_{k=0}^{N} (\theta_k - 1)\, \lambda_k \operatorname{Cov}_{\Omega^{(k)}}\bigl(\Psi_{(i)}, \Psi_{(j)}\bigr),$$

and in particular

$$\frac{\partial^2 \log Y}{\partial (\log A_i)^2} = \sum_{k=0}^{N} (\theta_k - 1)\, \lambda_k \operatorname{Var}_{\Omega^{(k)}}\bigl(\Psi_{(i)}\bigr).$$

In the Cobb–Douglas case $\theta_k = 1$ every second-order term vanishes.

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)

## Proof sketch

A proof must write out:

- the log-linearized equilibrium of the standard form: the first-order response of prices to technology, $d \log p = -\Psi\, d \log A$, with the single factor as numeraire;
- the response of each producer's expenditure shares,

    $$d\Omega_{kl} = (1 - \theta_k)\,\Omega_{kl}\bigl(d \log p_l - \sum_m \Omega_{km}\, d \log p_m\bigr);$$

- the propagation of these changes to the sales shares, which are the household's row of the Leontief inverse, $\lambda_i = \Psi_{0i}$, and the resulting covariance expression;
- the identification of $\partial \lambda_i/\partial \log A_j$ with the cross-partial of $\log Y$, from [Hulten's theorem](hulten-s-theorem.md) as an identity near the steady state, with the differentiability it requires.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4.1, Proposition 7 and equations (10)–(11), with its proof in the appendix. Locators are to NBER Working Paper 23145, revised September 2018, p. 24.
