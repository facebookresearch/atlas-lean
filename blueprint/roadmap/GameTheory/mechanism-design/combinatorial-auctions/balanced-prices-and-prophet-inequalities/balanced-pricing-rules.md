# Balanced pricing rules

In [the posted-price model](posted-price-mechanisms-for-general-feasibility-constraints.md), for $\alpha > 0$ and $\beta \ge 0$, a pricing rule $p^v$ for valuation profile $v$ is *$(\alpha, \beta)$-balanced* with respect to an allocation rule $\mathrm{ALG}$, an exchange-compatible family $(F_x)$ and an order of the agents where $\mathrm{ALG}$ maps valuation profiles to feasible outcomes and $x_{[i-1]}$ denotes $x$ with the outcomes of agents $i, \dots, n$ (in that order) set to the null outcome, if, for all $x \in F$,

$$
\sum_{i} p_i^v(x_i \mid x_{[i-1]}) \ge \frac{1}{\alpha} \big( v(\mathrm{ALG}(v)) - v(\mathrm{OPT}(v, F_x)) \big), \qquad \sum_{i} p_i^v(x_i' \mid x_{[i-1]}) \le \beta\, v(\mathrm{OPT}(v, F_x)) \ \text{ for all } x' \in F_x.
$$

It is *weakly $(\alpha, \beta_1, \beta_2)$-balanced* if the first inequality holds and the second is relaxed to

$$
\sum_i p_i^v(x_i' \mid x_{[i-1]}) \le \beta_1 v(\mathrm{OPT}(v, F_x)) + \beta_2 v(\mathrm{ALG}(v)).
$$

## Depends on

- [Posted-price mechanisms for general feasibility constraints](posted-price-mechanisms-for-general-feasibility-constraints.md)

## Proof depends on

None.

## Sources

- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Nonstochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20M1323850, Section 3, Definitions 3.1 and 3.4 (pp. 548, 551).
