# The CRRA cutoff wealth is asymptotically proportional to riskiness

*Setting.* Let $g$ be a gamble with riskiness $R(g)$, as on [the riskiness index page](riskiness-index-duality-characterization.md). For $\gamma > 0$, $u_\gamma$ is the [CRRA utility](../../arrow-pratt-measures-of-risk-aversion/crra-utility.md) with parameter $\gamma$ on its intended domain $(0, \infty)$: $u_\gamma(x) = x^{1-\gamma}/(1-\gamma)$ for $\gamma \ne 1$ and $u_1(x) = \log x$. Its [relative risk aversion is $\gamma$](../../arrow-pratt-measures-of-risk-aversion/relative-risk-aversion-crra-utility.md), so its absolute risk aversion is $\gamma/x$. For a wealth $w > -\min g$ (so that $w + g > 0$), call $w$ a *cutoff wealth* of $g$ for $\gamma$ if $\mathbb E[u_\gamma(w + g)] = u_\gamma(w)$.

**Theorem.** A CRRA agent with parameter $\gamma$ and initial wealth $w$ accepts $g$ if $w + \min g > \gamma R(g)$ and rejects it if $w + \max g < \gamma R(g)$. With $w_\gamma(g)$ the cutoff wealth of a CRRA agent with parameter $\gamma$, whenever it is well defined, $\lim_{\gamma \to \infty} w_\gamma(g)/\gamma = R(g)$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [CRRA (isoelastic) utility](../../arrow-pratt-measures-of-risk-aversion/crra-utility.md)

## Proof depends on

- [A gamble is accepted when risk aversion stays below the reciprocal of its riskiness](gambles-accepted-when-risk-aversion-below-reciprocal-riskiness.md)
- [CRRA utility has constant relative risk aversion](../../arrow-pratt-measures-of-risk-aversion/relative-risk-aversion-crra-utility.md)

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.C: CRRA utilities on the positive reals, statement (4.3.1) and the cutoff wealth $w_\gamma(g)$ (pp. 817–818, footnote 12), and Theorem C, p. 818; (4.3.1) follows from (4.3.2), proved in Section X.G, pp. 832–833.
