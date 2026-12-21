# The average markup elasticity is common to all country pairs

In the [monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md), under the choke-price assumption A1 and the Pareto assumption A2, take a trade equilibrium as on the page [Aggregate trade flows, profits and entry with variable markups](aggregate-trade-flows-profits-and-entry.md), with its notation $c_{ij} = w_i \tau_{ij}$, $z^*_{ij} = c_{ij}/P_j$, sales $x(c, v, Q_j, L_j)$, $\lambda_{ij} = X_{ij}/E_j$ and $\chi$, and with its assumptions $b_i < z^*_{ij}$ for all $i, j$ and $\chi$ finite. Assume that $\mu$ is differentiable on $(1, \infty)$, write $\rho(v) = d\ln\mu(v)/d\ln v$ for $v > 1$, and assume that the integral defining the average markup elasticity $\rho$ of the model converges absolutely. For $z \ge z^*_{ij}$ let

$$\lambda_{ij}(z) = \frac{N_i \, x(c_{ij}/z, \, z/z^*_{ij}, \, Q_j, L_j)}{\sum_k N_k \int_{z^*_{kj}}^\infty x(c_{kj}/z', \, z'/z^*_{kj}, \, Q_j, L_j) \, dG_k(z')}$$

be the share of the expenditure of country $j$ on goods of firms of country $i$ with productivity $z$, so that $\int_{z^*_{ij}}^\infty \lambda_{ij}(z) \, dG_i(z) = \lambda_{ij}$, and let

$$\rho_{ij} = \frac{1}{\lambda_{ij}} \int_{z^*_{ij}}^\infty \rho(z/z^*_{ij}) \, \lambda_{ij}(z) \, dG_i(z)$$

be the average of the firm-level markup elasticities over the sales of country $i$ in country $j$.

**Theorem.** For all countries $i$ and $j$, $\rho_{ij} = \rho$.

## Depends on

- [Monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md)
- [Aggregate trade flows, profits and entry with variable markups](aggregate-trade-flows-profits-and-entry.md)

## Proof depends on

None.

## Sources

- C. Arkolakis, A. Costinot, D. Donaldson and A. Rodríguez-Clare, "The elusive pro-competitive effects of trade", authors' version dated July 2017, <https://economics.mit.edu/sites/default/files/publications/ACDR_17-07-21.pdf>: Section 4.1, the definitions of $\lambda_{ij}(z)$ after equation (18) and of $\rho_{ij}$ and $\rho(v)$ before equation (19), and the claim with equation (20) that $\rho_{ij} = \rho$ for all $i, j$ under Assumption A2. The absolute convergence of the integral for $\rho$ and the differentiability of $\mu$ are this page's conventions. Published in *Review of Economic Studies* 86(1):46–80, 2019, <https://doi.org/10.1093/restud/rdx075> (not read; unverified).
