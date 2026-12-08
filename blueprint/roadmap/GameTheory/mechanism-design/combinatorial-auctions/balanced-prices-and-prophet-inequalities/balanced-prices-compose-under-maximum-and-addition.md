# Balanced prices compose under maximum and addition

In [the posted-price model](posted-price-mechanisms-for-general-feasibility-constraints.md), a valuation profile $\tilde v$ *supports* $v$ at an outcome $x$ if $\tilde v_i(y_i) \le v_i(y_i)$ for every $i$ and $y_i$ and $\tilde v_i(x_i) = v_i(x_i)$ for every $i$; an allocation rule $\mathrm{ALG}$ is *consistent* if for every $v$ and every $\tilde v$ supporting $v$ at $\mathrm{ALG}(v)$, $\tilde v(\mathrm{ALG}(\tilde v)) \ge \tilde v(\mathrm{ALG}(v))$ (Definition 5.1). Then: (i) if each valuation profile in a class $V$ has [$(\alpha, \beta)$-balanced](balanced-pricing-rules.md) prices with respect to a consistent allocation rule $\mathrm{ALG}$, then finite pointwise maxima of valuations in $V$ are priced by the prices of a supporting profile, with the same $(\alpha, \beta)$; (ii) if a valuation is additive over $m$ separate allocation problems each with $(\alpha, \beta)$-balanced prices for rules $\mathrm{ALG}^1, \dots, \mathrm{ALG}^m$, then the sum of those prices is $(\alpha, \beta)$-balanced for the joint problem under the componentwise rule $(\mathrm{ALG}^1, \dots, \mathrm{ALG}^m)$. The optimal allocation rule is consistent; with the single-item prices that post $\max_\ell v_\ell$ while the item is unsold, this gives posted prices within a factor $2$ for XOS combinatorial auctions.

## Depends on

- [Posted-price mechanisms for general feasibility constraints](posted-price-mechanisms-for-general-feasibility-constraints.md)
- [Balanced pricing rules](balanced-pricing-rules.md)

## Proof depends on

- [Balanced prices yield prophet inequalities](balanced-prices-yield-prophet-inequalities.md)

## Sources

- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Nonstochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20M1323850, Section 5, Definition 5.1, Lemma 5.2 and Theorems 5.3–5.4 (pp. 554–555), and Appendix B.
