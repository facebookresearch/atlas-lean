# A gamble is accepted when risk aversion stays below the reciprocal of its riskiness

*Setting.* A *gamble* $g$ is a real random variable taking finitely many values, each with positive probability, at least one negative, with $\mathbb E[g] > 0$; $R(g)$ is its riskiness, the unique positive solution of $\mathbb E[e^{-g/R(g)}] = 1$ ([the riskiness index page](riskiness-index-duality-characterization.md)). Let $I \subseteq \mathbb R$ be an open interval and $u : I \to \mathbb R$ twice continuously differentiable with $u' > 0$, and write $r(x) = -u''(x)/u'(x)$ for its [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md). For a wealth $w$ with $[w + \min g, w + \max g] \subseteq I$, the agent with utility $u$ *accepts* $g$ at $w$ when $\mathbb E[u(w + g)] > u(w)$.

**Proposition.** Let $J = [w + \min g, w + \max g] \subseteq I$.

1. If $r(x) < 1/R(g)$ for every $x \in J$, then $\mathbb E[u(w + g)] > u(w)$: the agent accepts $g$ at $w$.
2. If $r(x) > 1/R(g)$ for every $x \in J$, then $\mathbb E[u(w + g)] < u(w)$: the agent strictly rejects $g$ at $w$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md)

## Proof depends on

- [Riskiness is the reciprocal of the indifferent CARA coefficient](riskiness-is-reciprocal-of-indifferent-cara-coefficient.md)
- [CARA (exponential) utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md)
- [CARA utility has constant absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion-cara-utility.md)

Proof. Let $a = 1/R(g)$ and $v(x) = -e^{-a x}$, the [CARA utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md) with coefficient $a$. By the CARA page, $\mathbb E[v(w + g)] = v(w)$. On $J$, $v$ is a smooth increasing bijection onto $v(J)$, so $h = u \circ v^{-1}$ is twice continuously differentiable on $v(J)$ with $u = h \circ v$ on $J$. For $y = v(x)$,

$$h'(y) = \frac{u'(x)}{v'(x)} > 0, \qquad \frac{d}{dy} \log h'(y) = \frac{1}{v'(x)}\Big(\frac{u''(x)}{u'(x)} - \frac{v''(x)}{v'(x)}\Big) = \frac{a - r(x)}{v'(x)}.$$

1. If $r < a$ on $J$, then $h'$ is strictly increasing, so $h$ is strictly convex. The random variable $v(w + g)$ is not almost surely constant, since $g$ takes a negative and a positive value, so strict Jensen gives

    $$\mathbb E[u(w + g)] = \mathbb E[h(v(w + g))] > h(\mathbb E[v(w + g)]) = h(v(w)) = u(w).$$

2. If $r > a$ on $J$, then $h$ is strictly concave and the same argument gives the strict reverse inequality.

The source proves this by gluing CARA tails onto the utility and comparing with a CARA agent through its statement (4.2.2); the page proves it directly by writing $u$ as a function of the indifferent CARA utility (Pratt's representation), which also gives the strict inequalities. The page states the proposition for a utility defined on an interval containing the outcomes, which covers the constant-relative-risk-aversion utilities on the positive reals that the source applies it to; the source's general setting has utilities on all of $\mathbb R$.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.C, statement (4.3.2), p. 817; proof in Section X.G, pp. 832–833.
