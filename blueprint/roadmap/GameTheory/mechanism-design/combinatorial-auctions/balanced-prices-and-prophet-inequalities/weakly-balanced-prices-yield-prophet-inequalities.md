# Weakly balanced prices yield prophet inequalities

Suppose the pricing rules $(p^v)$ in [the posted-price model](posted-price-mechanisms-for-general-feasibility-constraints.md) are [weakly $(\alpha, \beta_1, \beta_2)$-balanced](balanced-pricing-rules.md) with respect to $\mathrm{ALG}$, one exchange-compatible family $(F_x)_{x \in X}$ used for every $v$, and an order of the agents, with $\beta_1 + \beta_2 \ge 1/\alpha$. Let $\bar p_i(x_i \mid y) = \mathbb E_{\tilde v \sim D}[p_i^{\tilde v}(x_i \mid y)]$. Then for $\delta = 1 / (\beta_1 + \max\{2\beta_2, 1/\alpha\})$ the posted-price mechanism with pricing rule $\delta \bar p$, approaching the agents in that order, has expected welfare at least

$$
\frac{1}{\alpha(2\beta_1 + 4\beta_2)}\, \mathbb E_v[v(\mathrm{ALG}(v))].
$$

## Depends on

- [Posted-price mechanisms for general feasibility constraints](posted-price-mechanisms-for-general-feasibility-constraints.md)
- [Balanced pricing rules](balanced-pricing-rules.md)

## Proof depends on

- [Balanced prices yield prophet inequalities](balanced-prices-yield-prophet-inequalities.md)

## Sources

- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Nonstochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20M1323850, Section 3.2, Theorem 3.5, and Appendix A (pp. 551, 559–560).
