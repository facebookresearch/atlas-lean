# Frictionless mean–variance optimizer and equilibrium drift

In the [two-agent mean–variance market with quadratic trading costs](two-agent-mean-variance-market-with-quadratic-trading-costs.md):

1. Given $\mu = \sigma\kappa$ with $\kappa \in H^2$, the position $\hat\varphi^n_t = \mu_t/(\gamma_n\sigma_t^2) - \beta^n_t/\sigma_t$ for $t \in (0, T]$ with $\sigma_t \ne 0$, and $\hat\varphi^n_t = x_n$ where $\sigma_t = 0$ or $t = 0$, is optimal for the frictionless problem of agent $n$.
2. For every admissible trading rate $\dot\varphi$ with position $\varphi = x_n + \int_0^\cdot \dot\varphi_t\,dt$,

    $$J^n_\lambda(\dot\varphi) = -E\int_0^T\Big(\frac{\gamma_n\sigma_t^2}{2}(\varphi_t - \hat\varphi^n_t)^2 + \frac\lambda2\dot\varphi_t^2\Big)dt + E\int_0^T\frac{\gamma_n}{2}\big((\sigma_t\hat\varphi^n_t)^2 - (\beta^n_t)^2\big)\,dt,$$

    so the problem with quadratic costs is equivalent to minimizing

    $$E\int_0^T(\frac{\gamma_n\sigma_t^2}{2}(\varphi_t - \hat\varphi^n_t)^2 + \frac\lambda2\dot\varphi_t^2)\,dt.$$

3. In any frictionless equilibrium, $\mu_t = \bar\gamma(s\sigma_t^2 + \sigma_t(\beta^1_t + \beta^2_t))$ for all $t$.

## Depends on

- [Two-agent mean–variance market with quadratic trading costs](two-agent-mean-variance-market-with-quadratic-trading-costs.md)

## Proof

Where $\sigma_t = 0$ we have $\mu_t = \sigma_t\kappa_t = 0$, so the integrand equals $-\frac{\gamma_n}{2}(\beta^n_t)^2$ whatever $\varphi_t$ is. Where $\sigma_t \ne 0$, the integrand is a strictly concave quadratic in $\varphi_t$ with derivative $\mu_t - \gamma_n\sigma_t(\sigma_t\varphi_t + \beta^n_t)$, which vanishes exactly at $\varphi_t = \hat\varphi^n_t$. So $\hat\varphi^n$ maximizes the integrand pointwise for $t > 0$; the value at $t = 0$ is set to $x_n$, which changes neither the integral nor admissibility. It is admissible: $\sigma\hat\varphi^n = (\kappa/\gamma_n - \beta^n)1_{\{\sigma \ne 0\}}$, which belongs to $H^2$ because $\kappa, \beta^n \in H^2$. Hence $J^n(\varphi) \le J^n(\hat\varphi^n)$ for every admissible $\varphi$, which proves the first claim.

For the identity, where $\sigma_t \ne 0$ the definition of $\hat\varphi^n$ gives $\mu_t = \gamma_n\sigma_t(\sigma_t\hat\varphi^n_t + \beta^n_t)$, so

$$\mu_t\varphi_t - \frac{\gamma_n}{2}(\sigma_t\varphi_t + \beta^n_t)^2 = -\frac{\gamma_n}{2}\big(\sigma_t^2\varphi_t^2 - 2\sigma_t^2\varphi_t\hat\varphi^n_t + (\beta^n_t)^2\big),$$

which equals the right side after completing the square in $\varphi_t$. Where $\sigma_t = 0$ both sides equal $-\frac{\gamma_n}{2}(\beta^n_t)^2$. The second term on the right does not depend on $\varphi$ and is integrable because $\sigma\hat\varphi^n, \beta^n \in H^2$, which gives the equivalence of the two problems. Integrating over $[0, T]$ and taking expectations gives the decomposition.

For the drift, where $\sigma_t \ne 0$ the frictionless optimizers are unique and market clearing $\hat\varphi^1_t + \hat\varphi^2_t = s$ reads

$$\frac{\mu_t}{\sigma_t^2}(\frac{1}{\gamma_1} + \frac{1}{\gamma_2}) - \frac{\beta^1_t + \beta^2_t}{\sigma_t} = s$$

that is, $\mu_t = \bar\gamma(s\sigma_t^2 + \sigma_t(\beta^1_t + \beta^2_t))$. Where $\sigma_t = 0$ both sides vanish.

## Sources

- M. Herdegen, J. Muhle-Karbe and D. Possamaï, "Equilibrium asset pricing with transaction costs", *Finance and Stochastics* 25(2):231–275, 2021, <https://doi.org/10.1007/s00780-021-00449-4>, read from arXiv:1901.10989v4, whose arXiv comment states that it is forthcoming in the journal: Section 3.1, (3.1) and Remark 3.1; Section 3.2, the decomposition before (3.2); Section 4.1, the drift formula before (4.1).
