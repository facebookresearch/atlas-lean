# Riskiness is continuous

*Setting.* Gambles and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md). Gambles $g_n$ and $g$ are random variables on one probability space; $g_n \to g$ *in probability* if $\mathbb P(|g_n - g| > \delta) \to 0$ for every $\delta > 0$.

**Proposition.** If the gambles $g_n$ are uniformly bounded and converge in probability to the gamble $g$, then $R(g_n) \to R(g)$. In particular $R(g_n) \to R(g)$ whenever $g_n \to g$ uniformly.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

Proof. Write $f_h(a) = \mathbb E[e^{-a h}]$. For a gamble $h$, $f_h$ is convex with $f_h(0) = 1$ and $f_h'(0) = -\mathbb E[h] < 0$, and $1/R(h)$ is its unique positive solution of $f_h = 1$ (the riskiness index page); so $f_h < 1$ exactly on $(0, 1/R(h))$ and $f_h > 1$ on $(1/R(h), \infty)$.

1. *Pointwise convergence.* Let $K$ bound $|g|$ and every $|g_n|$. For $a \ge 0$ and $|x|, |y| \le K$, $|e^{-ax} - e^{-ay}| \le a e^{aK} |x - y|$, and always $|e^{-ax} - e^{-ay}| \le 2 e^{aK}$. Splitting on the event $|g_n - g| > \delta$,

    $$|f_{g_n}(a) - f_g(a)| \le a e^{aK} \delta + 2 e^{aK}\, \mathbb P(|g_n - g| > \delta),$$

    so $\limsup_n |f_{g_n}(a) - f_g(a)| \le a e^{aK} \delta$ for every $\delta > 0$, and $f_{g_n}(a) \to f_g(a)$.

2. *The roots converge.* Let $\gamma = 1/R(g)$ and $0 < \delta < \gamma$. Then $f_g(\gamma - \delta) < 1 < f_g(\gamma + \delta)$, so by step 1, for all large $n$, $f_{g_n}(\gamma - \delta) < 1 < f_{g_n}(\gamma + \delta)$, which places $1/R(g_n)$ in $(\gamma - \delta, \gamma + \delta)$. Hence $1/R(g_n) \to \gamma$ and $R(g_n) \to R(g)$.
3. Uniform convergence of uniformly bounded gambles implies convergence in probability.

The source's proof (Section X.I) uses uniform convergence of $f_{g_n}$ on bounded intervals; pointwise convergence at the two points $\gamma \pm \delta$ is all the root argument needs, which the page uses instead.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.D (continuity, with footnotes 14 and 15 defining convergence in probability and uniform convergence), p. 819; proof in Section X.I, p. 833.
