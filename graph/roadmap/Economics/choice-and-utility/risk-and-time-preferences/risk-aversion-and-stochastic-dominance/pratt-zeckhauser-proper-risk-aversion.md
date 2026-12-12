# Pratt–Zeckhauser proper risk aversion

Pratt and Zeckhauser called a utility proper if an undesirable risk can never be made desirable by adding another independent undesirable risk, and showed that mixtures of exponential marginal utilities are proper.

**Setting.** Let $u \colon \mathbb{R} \to \mathbb{R}$ be increasing. A bounded risk $\tilde{x}$ is *undesirable at wealth* $w$ if $\mathbb{E}\,u(w + \tilde{x}) \le u(w)$. The utility is *proper* if for every $w$ and all independent bounded $\tilde{x}$, $\tilde{y}$ that are each undesirable at $w$, $\mathbb{E}\,u(w + \tilde{x} + \tilde{y}) \le \mathbb{E}\,u(w + \tilde{y})$.

**Theorem (Pratt and Zeckhauser 1987).** If there is a nonzero Borel measure $\mu$ on $(0, \infty)$ such that

$$
u'(x) = \int_{(0,\infty)} e^{-s x}\,d\mu(s) \quad \text{for all } x \in \mathbb{R},
$$

with the integral finite for every $x$, then $u$ is proper.

**Remarks.** CARA utility is the case where $\mu$ is a point mass. On the positive half-line, CRRA utilities have marginal utility $x^{-\gamma} = \Gamma(\gamma)^{-1}\int_0^\infty s^{\gamma - 1} e^{-s x}\,ds$ for $\gamma > 0$, so they are proper by the analogous statement on $(0, \infty)$.

## Depends on

- [CARA (exponential) utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md)
- [CRRA (isoelastic) utility](../../arrow-pratt-measures-of-risk-aversion/crra-utility.md)

## Proof depends on

None.

## Expansion

- For CARA utility, independence factorizes $\mathbb{E}e^{-s(w + \tilde{x} + \tilde{y})}$, so undesirability of $\tilde{x}$ is wealth independent and properness is immediate.
- For a mixture, write $u(w + t) - u(w)$ as an integral over $s$ of CARA-type terms weighted by $e^{-s w}\,d\mu(s)$.
- Put $g_Z(s)=(1-\mathbb{E}e^{-sZ})/s$ and $d\nu=e^{-sw}d\mu$. Each $g_Z$ is nonincreasing because its numerator is concave and vanishes at zero. Undesirability at $w$ gives $\int g_Z\,d\nu\le0$ for $Z=\tilde{x},\tilde{y}$. Tilting the normalized $\nu$ by $s$ weakly decreases the mean of each $g_Z$. Their covariance under the tilted measure is nonnegative, so $\int s g_{\tilde{x}}g_{\tilde{y}}\,d\nu\ge0$. Independence then gives the desired inequality: the utility gain from adding $\tilde{x}$ after $\tilde{y}$ is $\int g_{\tilde{x}}(1-s g_{\tilde{y}})\,d\nu\le0$.

## Sources

- [Pratt, J. W. and Zeckhauser, R. J. (1987). Proper risk aversion. Econometrica 55, 143.](https://doi.org/10.2307/1911160)
