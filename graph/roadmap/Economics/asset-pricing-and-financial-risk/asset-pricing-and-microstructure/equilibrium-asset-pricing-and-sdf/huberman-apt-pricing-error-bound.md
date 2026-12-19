# Arbitrage pricing theory: bounded sum of squared pricing errors

In a market with countably many assets whose returns follow a strict factor model with uniformly bounded idiosyncratic variances, absence of asymptotic arbitrage makes expected returns nearly linear in factor loadings: the sum of squared pricing errors stays bounded as assets are added.

**Setting.** Assets $i=1,2,\dots$ have returns following a [linear factor model](linear-factor-model-of-returns.md) $r_i=\mu_i+b_i^\top f+e_i$ with $K$ factors and strict factor structure: the $e_i$ are pairwise uncorrelated with $\operatorname{Var}(e_i)\le\bar\sigma^2<\infty$. The $n$-th economy contains assets $1,\dots,n$. An arbitrage portfolio in it is $c^n\in\mathbb{R}^n$ with $\sum_{i=1}^nc^n_i=0$. There is an asymptotic arbitrage if some subsequence of arbitrage portfolios satisfies

$$
E\Big[\sum_{i=1}^nc^n_ir_i\Big]\to\infty,\qquad \operatorname{Var}\Big(\sum_{i=1}^nc^n_ir_i\Big)\to0.
$$

**Theorem (Ross 1976; Huberman 1982).** If there is no asymptotic arbitrage, there are a constant $A<\infty$ and, for each $n$, coefficients $\rho^n_0\in\mathbb{R}$ and $\rho^n\in\mathbb{R}^K$ with

$$
\sum_{i=1}^n\big(\mu_i-\rho^n_0-b_i^\top\rho^n\big)^2\le A\qquad\text{for all }n.
$$

## Depends on

- [Linear factor model of asset returns](linear-factor-model-of-returns.md)

## Proof depends on

- [Linear factor model of asset returns](linear-factor-model-of-returns.md)

## Sources

- [Ross, The arbitrage theory of capital asset pricing (1976)](https://doi.org/10.1016/0022-0531(76)90046-6)
- [Huberman, A simple approach to arbitrage pricing theory (1982)](https://doi.org/10.1016/0022-0531(82)90098-9)
