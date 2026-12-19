# Ross characterization of separating return distributions

With a riskless asset, every risk-averse investor optimally holds the riskless asset plus one common risky fund exactly when each excess return is a loading times a common factor plus noise that is conditionally mean zero given the factor and that the fund diversifies away.

**Setting.** A one-period market with riskless gross return $R_f$ and $n\ge2$ risky gross returns $R_i$ with finite means. Investors maximize $E[u(W)]$ over portfolios for any strictly increasing concave $u$ for which the problem has a solution. Two-fund monetary separation means there is a risky portfolio $w$ ($\mathbf{1}^\top w=1$) such that, for every such investor and wealth, an optimal portfolio is a combination of the riskless asset and $w$.

**Theorem (Ross 1978).** The following conditional mean representation is sufficient for two-fund monetary separation: there are a random variable $Z$, constants $b_i$ and random variables $\varepsilon_i$ with

$$
R_i=R_f+b_iZ+\varepsilon_i,\qquad E[\varepsilon_i\mid Z]=0,\qquad \sum_{i=1}^nw_ib_i=1,\qquad \sum_{i=1}^nw_i\varepsilon_i=0,
$$

so that the fund return is $R_w=R_f+Z$.

## Expansion

- Sufficiency: any portfolio return equals the return of a combination of the riskless asset and the fund plus a term $\varepsilon$ with $E[\varepsilon\mid Z]=0$, so the portfolio is a mean-preserving spread of that combination and is weakly dominated for every concave $u$.
- Necessity: separation for all concave utilities means every portfolio return dominated in this sense; apply it with the deviation from the fund-based combination and use the Rothschild-Stiglitz characterization of second-order dominance.
- This forces each excess return minus its fund component to be a conditional-mean-zero noise given the fund return, which yields the stated factor form.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Ross, Mutual fund separation in financial theory: the separating distributions (1978)](https://doi.org/10.1016/0022-0531(78)90073-x)
