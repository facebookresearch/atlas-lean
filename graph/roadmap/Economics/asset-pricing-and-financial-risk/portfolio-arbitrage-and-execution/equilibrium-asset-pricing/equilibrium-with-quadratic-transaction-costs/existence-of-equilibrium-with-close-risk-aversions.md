# Existence of equilibrium with transaction costs for close risk aversions

In the [two-agent mean–variance market with quadratic trading costs](two-agent-mean-variance-market-with-quadratic-trading-costs.md), suppose that $\beta^1 + \beta^2 \in H^2_{\mathrm{BMO}}$ and $|\mathcal S|$ has finite exponential moments of all orders; that the frictionless equilibrium volatility $\bar\sigma$ belongs to $H^2_{\mathrm{BMO}}$; that $\beta^1, \beta^2 \in H^2_{\mathrm{BMO}}$; and that, with $Q^\beta \sim P$ of density

$$\mathcal E(-\int_0^\cdot(\gamma_2s\bar\sigma_t + \frac{\gamma_1\beta^1_t + \gamma_2\beta^2_t}{2})\,dW_t)_T,$$

the expectation

$$E^{Q^\beta}[\exp(p\int_0^T(\gamma_2s\bar\sigma_t + \frac{\gamma_1\beta^1_t + \gamma_2\beta^2_t}{2})^2\,dt)]$$

is finite for some $p > 2$. Then there is $R_{\max} > 0$ such that for every $R < R_{\max}$, if $|\gamma_1 - \gamma_2|$ is small enough, the coupled forward–backward system

$$d\varphi^1_t = \dot\varphi^1_t\,dt, \quad \varphi^1_0 = x_1, \qquad d\dot\varphi^1_t = \frac{\gamma_1 + \gamma_2}{2\lambda}\Big(\frac{\gamma_1\beta^1_t - \gamma_2\beta^2_t}{\gamma_1 + \gamma_2}\sigma_t - \frac{\gamma_2s}{\gamma_1 + \gamma_2}\sigma_t^2 + \varphi^1_t\sigma_t^2\Big)dt + \dot Z^1_t\,dW_t, \quad \dot\varphi^1_T = 0,$$

$$dS_t = \Big(\frac{\gamma_1 - \gamma_2}{2}\varphi^1_t\sigma_t^2 + \frac{\gamma_2s}{2}\sigma_t^2 + \frac{\gamma_1\beta^1_t + \gamma_2\beta^2_t}{2}\sigma_t\Big)dt + \sigma_t\,dW_t, \qquad S_T = \mathcal S,$$

has a unique solution $(S, \sigma)$ with

$$\|S - \bar S\|^2_{S^\infty} + \|\sigma - \bar\sigma\|^2_{H^2_{\mathrm{BMO}}(Q^\beta)} \le R^2$$

where $\bar S$ is the frictionless equilibrium price. Such a solution with $(\dot\varphi^1, \sigma) \in H^2 \times H^2_{\mathrm{BMO}}$ defines a Radner equilibrium with transaction costs, with drift

$$\mu_t = \sigma_t\big(\frac{\gamma_1\beta^1_t + \gamma_2\beta^2_t}{2} + \sigma_t(\frac{\gamma_2s}{2} + \frac{\gamma_1 - \gamma_2}{2}\varphi^1_t)\big).$$

## Depends on

- [Two-agent mean–variance market with quadratic trading costs](two-agent-mean-variance-market-with-quadratic-trading-costs.md)

## Proof depends on

- [Frictionless mean–variance optimizer and equilibrium drift](frictionless-mean-variance-optimizer-and-equilibrium-drift.md)
- [Explicit frictionless equilibrium price](explicit-frictionless-equilibrium-price.md)

## Proof route

By the tracking reformulation, each agent's optimal trading rate for a given volatility solves a linear forward–backward system, solved through a backward stochastic Riccati equation whose solution is bounded for $\sigma \in H^2_{\mathrm{BMO}}$. Market clearing for trading rates forces the stated drift and the coupled system, and sufficiently integrable solutions give equilibria. Existence near the frictionless equilibrium follows from a Picard iteration on the price component alone, with the positions rebuilt from the Riccati equation at each step; stability estimates for the Riccati equation make the iteration a contraction when $|\gamma_1 - \gamma_2|$ is small.

## Sources

- M. Herdegen, J. Muhle-Karbe and D. Possamaï, "Equilibrium asset pricing with transaction costs", *Finance and Stochastics* 25(2):231–275, 2021, <https://doi.org/10.1007/s00780-021-00449-4>, read from arXiv:1901.10989v4, whose arXiv comment states that it is forthcoming in the journal: Section 3.2, Lemmas 3.2–3.3; Section 4.2, (4.5)–(4.8), Proposition 4.6, Assumption 4.7 and Theorem 4.8; Sections 7–8, Theorem 7.5 and Theorem 8.3.
