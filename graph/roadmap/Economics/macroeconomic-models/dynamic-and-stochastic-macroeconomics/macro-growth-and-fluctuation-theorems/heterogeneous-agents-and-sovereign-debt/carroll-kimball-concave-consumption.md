# Carroll-Kimball concavity of the consumption function

With HARA utility and positive prudence, labor-income uncertainty makes the optimal consumption function concave in wealth, and strictly concave when absolute prudence is decreasing, so the marginal propensity to consume falls as wealth rises.

**Setting.** A consumer lives for dates $t=0,\dots,T$ and maximizes $\mathbb{E}_0\sum_{t=0}^{T}\beta^tu(c_t)$ with $\beta>0$, gross return $R>0$, wealth $w_{t+1}=R(w_t-c_t)+y_{t+1}$ and random labor income $y_{t+1}$ independent of choices, with no liquidity constraints beyond solvency at $T$. Utility is HARA, $u'(c)=(\alpha+\gamma c)^{-1/\gamma}$ type with $u'>0$, $u''<0$, $u'''>0$ on its domain, and $c_t(w)$ denotes optimal consumption at date $t$ on the set of wealth levels where the problem has a solution.

**Theorem (Carroll and Kimball 1996).**

1. For each $t$, $c_t(w)$ is concave in $w$.
2. If absolute prudence $-u'''/u''$ is strictly decreasing (HARA other than exponential) and a future additive income innovation is genuinely nondegenerate conditional on the current information (for example, independent nondegenerate income shocks), then the strict-concavity result applies on the interior wealth region covered by the backward Euler recursion. Where differentiable, $c_t'(w)$ is strictly decreasing there.
3. Without income uncertainty, or with exponential utility, $c_t$ is linear in $w$.

## Expansion

- At $T$, $c_T(w)=w$ is linear; proceed by backward induction on the Euler equation $u'(c_t(w))=\beta R\,\mathbb{E}[u'(c_{t+1}(R(w-c_t(w))+y_{t+1}))]$.
- For HARA, $(u')^{-\gamma}$ is affine in consumption, so concavity of $c_{t+1}$ makes the expected marginal utility, inverted through the affine transform, a concave function of saving.
- Strict decrease of absolute prudence turns the mixing over nondegenerate income into strict concavity.

## Depends on

None.

## Proof depends on

None.

## Sources

Original paper: Christopher D. Carroll and Miles S. Kimball (1996), On the concavity of the consumption function, Econometrica 64(4), 981-992. Related record by Carroll restating and extending the result:

- [Carroll (2001), A Theory of the Consumption Function, With and Without Liquidity Constraints, Journal of Economic Perspectives](https://doi.org/10.1257/jep.15.3.23)
