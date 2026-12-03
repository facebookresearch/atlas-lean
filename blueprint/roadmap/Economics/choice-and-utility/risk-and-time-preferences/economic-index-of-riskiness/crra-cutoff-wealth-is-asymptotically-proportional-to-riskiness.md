# The CRRA cutoff wealth is asymptotically proportional to riskiness

*Setting.* Let $g$ be a gamble with riskiness $R(g)$, as on [the riskiness index page](riskiness-index-duality-characterization.md). For $\gamma > 0$, $u_\gamma$ is the [CRRA utility](../../arrow-pratt-measures-of-risk-aversion/crra-utility.md) with parameter $\gamma$ on its intended domain $(0, \infty)$: $u_\gamma(x) = x^{1-\gamma}/(1-\gamma)$ for $\gamma \ne 1$ and $u_1(x) = \log x$. Its [relative risk aversion is $\gamma$](../../arrow-pratt-measures-of-risk-aversion/relative-risk-aversion-crra-utility.md), so its absolute risk aversion is $\gamma/x$. For a wealth $w > -\min g$ (so that $w + g > 0$), call $w$ a *cutoff wealth* of $g$ for $\gamma$ if $\mathbb E[u_\gamma(w + g)] = u_\gamma(w)$.

**Theorem.**

1. For every $\gamma > 0$, every cutoff wealth $w$ of $g$ for $\gamma$ satisfies

    $$\gamma R(g) - \max g \le w \le \gamma R(g) - \min g.$$

2. If $\gamma R(g) > \max g - \min g$, a cutoff wealth of $g$ for $\gamma$ exists.
3. Consequently, for any choice $w_\gamma(g)$ of a cutoff wealth for each sufficiently large $\gamma$,

    $$\lim_{\gamma \to \infty} \frac{w_\gamma(g)}{\gamma} = R(g).$$

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [CRRA (isoelastic) utility](../../arrow-pratt-measures-of-risk-aversion/crra-utility.md)

## Proof depends on

- [A gamble is accepted when risk aversion stays below the reciprocal of its riskiness](gambles-accepted-when-risk-aversion-below-reciprocal-riskiness.md)
- [CRRA utility has constant relative risk aversion](../../arrow-pratt-measures-of-risk-aversion/relative-risk-aversion-crra-utility.md)

Proof. Apply the acceptance proposition to $u_\gamma$ on $I = (0, \infty)$, where $r(x) = \gamma/x$.

1. If $w + \min g > \gamma R(g)$, then $r(x) < 1/R(g)$ on $[w + \min g, w + \max g]$, so $\mathbb E[u_\gamma(w + g)] > u_\gamma(w)$ and $w$ is not a cutoff wealth. If $w + \max g < \gamma R(g)$, then $r(x) > 1/R(g)$ on that interval, so $\mathbb E[u_\gamma(w + g)] < u_\gamma(w)$ and again $w$ is not a cutoff wealth.
2. $D(w) = \mathbb E[u_\gamma(w + g)] - u_\gamma(w)$ is continuous on $(-\min g, \infty)$. Under the hypothesis, $w_0 = \gamma R(g) - \max g > -\min g$. Pick $w_- \in (-\min g, w_0)$ and $w_+ > \gamma R(g) - \min g$; the two cases of step 1 give $D(w_-) < 0 < D(w_+)$, and the intermediate value theorem gives a zero between them.
3. Dividing the bounds of step 1 by $\gamma$ gives $R(g) - \max g/\gamma \le w_\gamma(g)/\gamma \le R(g) - \min g/\gamma$, and both sides tend to $R(g)$.

This page proves that the cutoff wealth exists for large $\gamma$ and states the limit for any choice of cutoff wealths.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.C: CRRA utilities on the positive reals, statement (4.3.1) and the cutoff wealth $w_\gamma(g)$ (pp. 817–818, footnote 12), and Theorem C, p. 818; (4.3.1) follows from (4.3.2), proved in Section X.G, pp. 832–833.
