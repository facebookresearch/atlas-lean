# Cass-Stiglitz preference characterization of two-fund separation

Two-fund monetary separation holds for every distribution of asset returns exactly when all investors have utilities with linear risk tolerance and a common slope; without a riskless asset, separation for all distributions further requires power or logarithmic utility with common curvature, or quadratic utility.

**Setting.** Use the source's universal class of sufficiently rich markets, including economies with more than two risky assets for the necessity of part (ii), and portfolio problems with interior optima on the utilities' respective domains; part (i) includes a riskless asset. The necessity is not a characterization in a fixed market offering only two risky funds. Investors $k$ choose portfolios to maximize $E[u_k(W_k)]$ for terminal wealth $W_k$, with $u_k$ strictly increasing, strictly concave and three times differentiable on its domain. Separation means that there are two funds such that, for every initial wealth level and every investor, the optimal portfolio is a combination of the two funds; funds may depend on the return distribution but not on wealth or the investor.

**Theorem (Cass and Stiglitz 1970).** (i) With a riskless asset, monetary separation (riskless asset plus one common risky fund) holds for all return distributions if and only if

$$
-\frac{u_k'(w)}{u_k''(w)}=a_k+bw\qquad\text{for every investor }k,
$$

with individual $a_k$ and a common $b$ (exponential when $b=0$, power or logarithmic when $b>0$, quadratic when $b=-1$). (ii) Without a riskless asset, separation holds for all return distributions if and only if either all $a_k=0$ with a common $b>0$ (power or logarithmic utility with equal relative risk aversion $1/b$) or all investors have quadratic utility.

## Expansion

- Sufficiency: under linear risk tolerance with common slope, the first-order conditions imply that optimal risky holdings are affine in wealth with a common direction, giving the separating fund.
- Necessity: take two-state and three-state return distributions; separation for all of them forces the ratio of risky holdings to be independent of wealth, which yields a differential equation for $u_k'$.
- Solving the differential equation gives marginal utility of the form $(a_k+bw)^{-1/b}$ or exponential; without a riskless asset, the extra restriction comes from requiring the fund mix to be wealth-independent when no asset is riskless.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Cass and Stiglitz, The structure of investor preferences and asset returns, and separability in portfolio allocation (1970)](https://doi.org/10.1016/0022-0531(70)90002-5)
