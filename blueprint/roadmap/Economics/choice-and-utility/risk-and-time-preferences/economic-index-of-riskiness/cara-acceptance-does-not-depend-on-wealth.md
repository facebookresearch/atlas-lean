# An agent has constant absolute risk aversion exactly when its acceptance of gambles does not depend on wealth

*Setting.* Agents (strictly increasing, strictly concave, twice continuously differentiable utilities $u : \mathbb R \to \mathbb R$), gambles and acceptance are as on [the riskiness index page](riskiness-index-duality-characterization.md); $\rho_u(w) = -u''(w)/u'(w)$ is the [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md) of $u$ at wealth $w$. The agent has *constant absolute risk aversion* if $\rho_u$ is constant.

**Proposition.** An agent $u$ has constant absolute risk aversion if and only if, for every gamble $g$ and all wealth levels $w, w'$, $u$ accepts $g$ at $w$ exactly when it accepts $g$ at $w'$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md)

## Proof depends on

- [Comparative risk aversion through Arrow–Pratt coefficients](comparative-risk-aversion-by-arrow-pratt-coefficients.md)

Proof. Apply statement 2 of the comparative page with $i = j = u$. The agent $u$ is uniformly no less risk averse than itself exactly when, whenever $u$ accepts a gamble at some wealth, it accepts it at every wealth, which is the wealth-independence in the proposition. Statement 2 says this holds if and only if $\rho_u(w_1) \ge \rho_u(w_2)$ for all $w_1, w_2$; applying it with the two wealth levels in both orders, this says $\rho_u$ is constant.

The source proves the "if" direction separately, through the probability premium of small even-money bets; the page derives both directions from the comparative statement (4.1.2), which the source states for any two agents and so covers one agent compared with itself.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.B, statement (4.2.1), p. 816; proof in Section X.E, p. 832.
