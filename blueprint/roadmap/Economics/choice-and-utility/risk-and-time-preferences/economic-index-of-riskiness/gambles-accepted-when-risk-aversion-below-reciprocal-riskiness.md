# A gamble is accepted when risk aversion stays below the reciprocal of its riskiness

*Setting.* A *gamble* $g$ is a real random variable taking finitely many values, each with positive probability, at least one negative, with $\mathbb E[g] > 0$; $R(g)$ is its riskiness, the unique positive solution of $\mathbb E[e^{-g/R(g)}] = 1$ ([the riskiness index page](riskiness-index-duality-characterization.md)). Let $I \subseteq \mathbb R$ be an open interval and $u : I \to \mathbb R$ be a strictly increasing, strictly concave, twice continuously differentiable utility function (as on the riskiness index page, on $I$ so as to cover CRRA utilities on $(0, \infty)$), and write $r(x) = -u''(x)/u'(x)$ for its [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md). For a wealth $w$ with $[w + \min g, w + \max g] \subseteq I$, the agent with utility $u$ *accepts* $g$ at $w$ when $\mathbb E[u(w + g)] > u(w)$ and *rejects* it otherwise.

**Proposition.** Let $J = [w + \min g, w + \max g] \subseteq I$.

1. If $r(x) < 1/R(g)$ for every $x \in J$, then the agent accepts $g$ at $w$.
2. If $r(x) > 1/R(g)$ for every $x \in J$, then the agent rejects $g$ at $w$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md)

## Proof depends on

- [Riskiness is the reciprocal of the indifferent CARA coefficient](riskiness-is-reciprocal-of-indifferent-cara-coefficient.md)
- [CARA (exponential) utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md)
- [CARA utility has constant absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion-cara-utility.md)

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.C, statement (4.3.2), p. 817; proof in Section X.G, pp. 832–833.
