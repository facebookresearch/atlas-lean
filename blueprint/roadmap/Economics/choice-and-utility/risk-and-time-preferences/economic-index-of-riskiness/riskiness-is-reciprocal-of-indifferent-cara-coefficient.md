# Riskiness is the reciprocal of the indifferent CARA coefficient

For a gamble $g$ as on [the riskiness index page](riskiness-index-duality-characterization.md), the riskiness $R(g)$ is $1/\alpha$, where $\alpha > 0$ is the coefficient of absolute risk aversion of the constant-absolute-risk-aversion utility $u_\alpha(x) = -e^{-\alpha x}$ that is indifferent between taking and not taking $g$, that is, $\mathbb{E}[u_\alpha(w + g)] = u_\alpha(w)$ at a wealth $w$. A CARA agent $u_\beta$ with $0 < \beta < \alpha$ accepts $g$, and one with $\beta > \alpha$ rejects it.

Proof (from (3.1) and the form of CARA utilities): $\mathbb{E}[u_\alpha(w+g)] = u_\alpha(w)$ reads $e^{-\alpha w}\,\mathbb{E}[e^{-\alpha g}] = e^{-\alpha w}$, which is $\mathbb{E}[e^{-g/R(g)}] = 1$ with $\alpha = 1/R(g)$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [CARA (exponential) utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md)
- [CARA utility has constant absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion-cara-utility.md)

## Proof depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [CARA (exponential) utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md)

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.B (CARA utilities $u(w) = -e^{-aw}$ with $a > 0$; the cutoff parameter: the gamble is accepted by CARA agents with a smaller parameter and rejected by those with a larger one) and Theorem B with its proof from (3.1) and the form of CARA utilities. The accept/reject clause is (4.2.2) with the cutoff remark that follows it; its proof (Section X.F) uses that $f(a) = \mathbb E[e^{-ag}] - 1$ is convex with $f(0) = 0$, $f < 0$ on $(0, 1/R(g))$, $f(1/R(g)) = 0$ and $f > 0$ beyond, as shown at the start of the proof of Theorem A.
