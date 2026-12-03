# Shadow price and optimal policy for logarithmic utility with transaction costs

For the [Merton problem with proportional transaction costs](merton-problem-with-proportional-transaction-costs.md), assume $0 < \mu < \sigma^2$ and let $g$ solve the [free boundary problem](free-boundary-problem-for-the-shadow-price.md) on $[\underline\beta, \bar\beta]$. Let $\beta$ be the diffusion on $[\underline\beta, \bar\beta]$ with instantaneous reflection at the endpoints, started according to the initial endowment, and let $\tilde S = S\exp(g(\beta))$. Then $\tilde S$ is a shadow price process, and the pair that holds the fraction $1/(1 + e^{-\beta_t})$ of wealth $\tilde V$ in stock, after an initial bulk trade if the endowment lies outside the no-trade region, and consumes at rate $\delta\tilde V$, is optimal in the market with transaction costs.

## Depends on

- [Merton problem with proportional transaction costs](merton-problem-with-proportional-transaction-costs.md)

## Proof depends on

- [Free boundary problem for the shadow price](free-boundary-problem-for-the-shadow-price.md)
- [Frictionless prices within the spread dominate the market with transaction costs](frictionless-prices-within-the-spread-dominate-transaction-costs.md)

## Proof route

The reflected diffusion $\beta$ exists as the solution of a Skorokhod equation, and $C = g(\beta)$ is an Itô process with values in $[\underline C, \bar C]$ by the boundary conditions $g' = 0$, so $\tilde S$ lies within the spread. The equation for $g$ is built so that the log-optimal policy for the frictionless price $\tilde S$, which holds the fraction $1/(1 + e^{-\beta})$ in stock and consumes $\delta\tilde V$, changes its stock holdings only when $\tilde S$ equals the bid or the ask price. Such a policy is self-financing and admissible with transaction costs, and by the domination of the market with costs by the frictionless market it is optimal there, which also makes $\tilde S$ a shadow price.

## Sources

- J. Kallsen and J. Muhle-Karbe, "On using shadow prices in portfolio optimization with transaction costs", *The Annals of Applied Probability* 20(4):1341–1358, 2010, <https://doi.org/10.1214/09-AAP648>, read from the IMS electronic reprint arXiv:1010.4989v1, which differs from the original only in pagination and typographic detail: Section 4, Lemmas 4.3–4.5, (4.10) and Theorem 4.6 with its proof.
