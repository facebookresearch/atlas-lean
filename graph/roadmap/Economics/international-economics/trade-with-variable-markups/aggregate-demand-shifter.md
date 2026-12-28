# The aggregate demand shifter with variable markups

In the [monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md), with demand parameter $\beta \in \{0, 1\}$ and under the choke-price assumption A1 and the Pareto assumption A2, take a trade equilibrium as on the page [Aggregate trade flows, profits and entry with variable markups](aggregate-trade-flows-profits-and-entry.md), with its notation $c_{ij} = w_i \tau_{ij}$, $z^*_{ij} = c_{ij}/P_j$, $\lambda_{ij} = X_{ij}/E_j$, $\chi$ and $\zeta$, and with its assumptions $b_i < z^*_{ij}$ for all $i, j$ and $\chi$ finite. Let $\phi = 1$ under free entry and $\phi = 0$ under restricted entry, and assume that

$$\kappa = \theta \int_1^\infty \Bigl[H\Bigl(\frac{\mu(v)}{v}\Bigr)\Bigr]^{\beta} \Bigl[\frac{\mu(v)}{v} D\Bigl(\frac{\mu(v)}{v}\Bigr)\Bigr]^{1-\beta} v^{-1-\theta} \, dv$$

is finite and positive. Take the labor of country $j$ as numeraire, $w_j = 1$.

**Theorem.** With $S_j = \sum_i N_i b_i^{\theta} c_{ij}^{-\theta}$, the demand shifters of country $j$ satisfy

$$\kappa \, Q_j^{1-\beta} P_j^{\theta+1-\beta} S_j = (1 - \zeta)^{(1-\phi)(\beta-1)}, \qquad \chi^{\beta} Q_j P_j^{\beta(1+\theta)} S_j^{\beta} = (1 - \zeta)^{-(1-\phi)\beta},$$

and therefore

$$P_j = \Bigl(\kappa \, (1 - \zeta)^{(\phi-1)(\beta-1)} S_j\Bigr)^{-1/(\theta+1-\beta)}.$$

Consequently, for a small trade shock along which $w_j = 1$ is kept, every equilibrium variable changes differentiably and $d$ denotes its first-order change,

$$d\ln P_j = \frac{\theta}{\theta + 1 - \beta} \sum_i \lambda_{ij} \, d\ln c_{ij}.$$

## Depends on

- [Monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md)
- [Aggregate trade flows, profits and entry with variable markups](aggregate-trade-flows-profits-and-entry.md)

## Proof depends on

- [Aggregate trade flows, profits and entry with variable markups](aggregate-trade-flows-profits-and-entry.md): income per capita $y_j = 1/(1 - \zeta)$ under restricted entry and $y_j = 1$ under free entry, measures of firms that do not depend on $\tau$, and the trade shares $\lambda_{ij} = N_i b_i^{\theta} c_{ij}^{-\theta}/S_j$.

## Sources

- C. Arkolakis, A. Costinot, D. Donaldson and A. Rodríguez-Clare, "The elusive pro-competitive effects of trade", authors' version dated July 2017, <https://economics.mit.edu/sites/default/files/publications/ACDR_17-07-21.pdf>: Section 4.1, equations (22)–(24) with the definitions of $\kappa$ and $\phi$, from the demand system (2) and (3) of Section 2.1. The finiteness and positivity of $\kappa$ and the differentiable dependence of equilibrium variables along the shock are this page's hypotheses. Published in *Review of Economic Studies* 86(1):46–80, 2019, <https://doi.org/10.1093/restud/rdx075> (not read; unverified).
