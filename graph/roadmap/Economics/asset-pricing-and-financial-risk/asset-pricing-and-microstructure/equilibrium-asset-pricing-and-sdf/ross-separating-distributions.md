# Ross characterization of separating return distributions

With a riskless asset, every risk-averse investor optimally holds the riskless asset plus one common risky fund if each excess return is a loading times a common factor plus noise that is conditionally mean zero given the factor and that the fund diversifies away. For bounded returns without arbitrage, not all of them with the riskless mean, this structure is also necessary.

**Setting.** A one-period market with riskless gross return $R_f$ and $n\ge2$ risky gross returns $R_i$ with finite means. Investors maximize $E[u(W)]$ over portfolios for any strictly increasing concave $u$ for which the problem has a solution. Two-fund monetary separation means there is a risky portfolio $w$ ($\mathbf{1}^\top w=1$) such that, for every such investor and wealth, an optimal portfolio is a combination of the riskless asset and $w$.

**Theorem (Ross 1978).** The following conditional mean representation is sufficient for two-fund monetary separation: there are a random variable $Z$, constants $b_i$ and random variables $\varepsilon_i$ with

$$
R_i=R_f+b_iZ+\varepsilon_i,\qquad E[\varepsilon_i\mid Z]=0,\qquad \sum_{i=1}^nw_ib_i=1,\qquad \sum_{i=1}^nw_i\varepsilon_i=0,
$$

so that the fund return is $R_w=R_f+Z$.

**Converse.** Let the returns be bounded and free of arbitrage, and let at least one excess return $R_i-R_f$ have nonzero mean. If two-fund monetary separation holds with the portfolio $w$, then the representation holds with $Z=R_w-R_f$.

## Expansion

- Sufficiency: any portfolio return equals the return of a combination of the riskless asset and the fund plus a term $\varepsilon$ with $E[\varepsilon\mid Z]=0$, so the portfolio is a mean-preserving spread of that combination and is weakly dominated for every concave $u$.
- Necessity: write $x_i=R_i-R_f$ and $Z=R_w-R_f$. If $E[Z]=0$, a strictly risk-averse investor would hold only the riskless asset, although a small position in an excess return with nonzero mean improves on it. So $E[Z]\ne0$, say $E[Z]>0$ (otherwise argue with a short position in the fund). Since there is no arbitrage, $Z$ takes negative values with positive probability, so $E[v_0(Z)Z]=0$ for $v_0(z)=e^{-az}$ with a suitable $a>0$. Let $g$ be continuously differentiable with $E[g(Z)Z]=0$. For small $|\epsilon|$ the function $v_0+\epsilon g$ is positive and strictly decreasing on the range of $Z$, so it can be continued to $v$ such that $v(W-R_f)$ is the marginal utility of an investor for whom the problem has a solution. Among the combinations of the riskless asset and the fund, holding exactly the fund is best for this investor, by the first-order condition; by separation it is best among all portfolios. Hence $E[(v_0+\epsilon g)(Z)\,x_i]=0$ for all $i$, and so $E[g(Z)\,x_i]=0$. It follows that $E[g(Z)\,x_i]=b_iE[g(Z)Z]$ for all continuously differentiable $g$ with constants $b_i$, that is $E[x_i\mid Z]=b_iZ$. Put $\varepsilon_i=x_i-b_iZ$; the two sum conditions follow from $\sum_iw_ix_i=Z$.
- Without an excess return of nonzero mean the condition is not necessary. When all excess returns have mean zero, holding only the riskless asset is optimal for every such investor. Take $R_f=6$ and the four equally likely excess-return pairs $(1,0)$, $(0,1)$, $(2,4)$ and $(-3,-5)$, whose sum is zero. No two of their chords are parallel, so a fund return takes equal values on at most two of the four points, and the other two would have to lie on the line spanned by $(b_1,b_2)$. But no two of the points lie on the same line through zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Ross, Mutual fund separation in financial theory: the separating distributions (1978)](https://doi.org/10.1016/0022-0531(78)90073-x)
