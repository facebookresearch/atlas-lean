# Distance to the frontier in the horizontal economy

Consider the horizontal economy of [horizontal and roundabout economies with markups](horizontal-and-roundabout-economies-with-markups.md): producers $1, \dots, N$ produce linearly from labor, the only factor, and the household aggregates their goods with a CES of elasticity $\theta_0$. Let $\lambda_i$ be the sales shares at the efficient equilibrium. For markups $\mu_k = \exp(\Delta\log\mu_k)$, write

$$\operatorname{Var}_\lambda(\Delta\log\mu) = \sum_i \lambda_i (\Delta\log\mu_i)^2 - (\sum_i \lambda_i \Delta\log\mu_i)^2.$$

**Theorem.** Up to terms of third order in $\Delta\log\mu$, the distance to the frontier is

$$\mathcal L = \frac12\,\theta_0 \operatorname{Var}_\lambda(\Delta \log \mu).$$

**Proof.** Apply the single-factor formula of the [distance to the efficient frontier](distance-to-the-efficient-frontier.md),

$$\mathcal L = \frac12\sum_j \lambda_j\theta_j\operatorname{Var}_{\Omega^{(j)}}(\sum_k \Psi_{(k)}\Delta\log\mu_k),$$

with weights at the efficient equilibrium. Write final demand as producer $0$, with $\lambda_0 = 1$.

- Each producer $j \ge 1$ has the single input labor, so its row of $\Omega$ is a point mass, and every variance under it is $0$.
- There are no intermediate inputs among goods, so $\Psi_{xk} = \delta_{xk}$ for goods $x, k$. Hence the vector $\sum_k \Psi_{(k)}\Delta\log\mu_k$ has entry $\Delta\log\mu_x$ at each good $x$.
- The household's row of $\Omega$ is its expenditure shares, which equal the sales shares $\lambda_x$, since all sales are final.

So the only term left is $\frac12\,\theta_0\operatorname{Var}_\lambda(\Delta\log\mu)$. ∎

The distance therefore depends on the joint distribution of sales shares and markups, not only on the marginal distribution of the markups.

## Depends on

- [Horizontal and roundabout economies with markups](horizontal-and-roundabout-economies-with-markups.md)
- [Distance to the efficient frontier](distance-to-the-efficient-frontier.md)

## Proof depends on

- [Distance to the efficient frontier](distance-to-the-efficient-frontier.md)

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 5.1, the relation to Hsieh and Klenow (2009) in a simple example, equation (19). Locators are to NBER Working Paper 24007, revised October 2020. Pages 34–35.
