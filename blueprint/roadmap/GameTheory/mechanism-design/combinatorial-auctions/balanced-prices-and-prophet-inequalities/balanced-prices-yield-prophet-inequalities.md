# Balanced prices yield prophet inequalities

Suppose the pricing rules $(p^v)$ in [the posted-price model](posted-price-mechanisms-for-general-feasibility-constraints.md) are [$(\alpha, \beta)$-balanced](balanced-pricing-rules.md) with respect to $\mathrm{ALG}$, one exchange-compatible family $(F_x)_{x \in X}$ used for every $v$, and an order of the agents. Let $\delta = \alpha / (1 + \alpha\beta)$ and

$$
\bar p_i(x_i \mid y) = \mathbb E_{\tilde v}[p_i^{\tilde v}(x_i \mid y)].
$$

Then the posted-price mechanism with pricing rule $\delta \bar p$, approaching agents in that order, has expected welfare at least

$$
\frac{1}{1 + \alpha\beta}\, \mathbb E_v[v(\mathrm{ALG}(v))].
$$

## Proof sketch

Lower-bound utilities by letting each agent consider buying its part of the optimal residual outcome for an independent sample of the others' values, using the second balancedness inequality, and lower-bound revenue by the first; adding the two bounds and choosing $\delta$ to balance them gives the welfare guarantee.

## Depends on

- [Posted-price mechanisms for general feasibility constraints](posted-price-mechanisms-for-general-feasibility-constraints.md)
- [Balanced pricing rules](balanced-pricing-rules.md)

## Proof depends on

None.

## Sources

- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Nonstochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20M1323850, Section 3, Theorem 3.2 and its proof (pp. 549–550).
