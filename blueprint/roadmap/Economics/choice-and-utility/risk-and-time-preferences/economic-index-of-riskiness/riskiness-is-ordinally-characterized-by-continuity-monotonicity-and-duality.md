# Continuity, monotonicity and duality characterize riskiness up to order

*Setting.* Gambles, agents, acceptance, the relation $i \rhd j$ (uniformly more risk-averse), indices and the duality axiom are as on [the riskiness index page](riskiness-index-duality-characterization.md); $R$ is the riskiness. Gambles are taken as random variables on a common probability space. For gambles $g, g^*$, $g$ *first-order dominates* $g^*$ if $g \ge g^*$ surely and $g > g^*$ with positive probability. An index $Q$ is

- *first-order monotonic* if $Q(g) < Q(g^*)$ whenever $g$ first-order dominates $g^*$;
- *continuous* if $Q(g_n) \to Q(g)$ whenever the gambles $g_n$ are uniformly bounded and converge to the gamble $g$ in probability.

$Q$ is *ordinally equivalent* to $R$ if $Q(g) > Q(h) \iff R(g) > R(h)$ for all gambles $g, h$.

**Theorem.** Every continuous, first-order monotonic index that satisfies duality is ordinally equivalent to $R$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [Riskiness is the reciprocal of the indifferent CARA coefficient](riskiness-is-reciprocal-of-indifferent-cara-coefficient.md)

Proof. Write $f_g(a) = \mathbb E[e^{-a g}]$; it is convex, $f_g(0) = 1$, $f_g'(0) = -\mathbb E[g] < 0$, and $1/R(g)$ is its unique positive solution of $f_g = 1$ (the riskiness index page). Hence $f_g < 1$ exactly on $(0, 1/R(g))$ and $f_g > 1$ on $(1/R(g), \infty)$.

- *Shifts.* For a gamble $g$ and $\varepsilon \in (-\mathbb E[g], -\min g)$, $g + \varepsilon$ is a gamble, and $f_{g+\varepsilon}(a) = e^{-a\varepsilon} f_g(a)$. Let $\varphi(\varepsilon) = 1/R(g + \varepsilon)$, the unique $a > 0$ with $f_g(a) = e^{a\varepsilon}$. If $\varepsilon < \varepsilon'$ and $a = \varphi(\varepsilon)$, then $f_{g+\varepsilon'}(a) = e^{a(\varepsilon - \varepsilon')} < 1$, so $a < \varphi(\varepsilon')$: $\varphi$ is strictly increasing, that is, $R(g + \varepsilon)$ is strictly decreasing in $\varepsilon$. For $\delta > 0$,

    $$f_{g+\varepsilon}(\varphi(\varepsilon) - \delta) < 1 < f_{g+\varepsilon}(\varphi(\varepsilon) + \delta);$$

    both strict inequalities persist for $\varepsilon'$ near $\varepsilon$, which places $\varphi(\varepsilon')$ in $(\varphi(\varepsilon) - \delta, \varphi(\varepsilon) + \delta)$. So $\varphi$, and $\varepsilon \mapsto R(g + \varepsilon)$, is continuous.

- *Reversed order is impossible.* Suppose $Q(g) > Q(h)$ and $R(g) < R(h)$. Put $\gamma = 1/R(g) > \eta = 1/R(h)$, choose $\gamma > m > n > \eta$, and let agents $i$ and $j$ have the CARA utilities $-e^{-mx}$ and $-e^{-nx}$. By the CARA page, a CARA agent with coefficient $\beta$ accepts a gamble $f$ (at every wealth) when $\beta < 1/R(f)$ and rejects it when $\beta > 1/R(f)$; acceptance does not depend on wealth, since $\mathbb E[-e^{-\beta(w+f)}] > -e^{-\beta w}$ reads $\mathbb E[e^{-\beta f}] < 1$.
    - $i \rhd j$: if $i$ accepts $f$ at some wealth, then $m < 1/R(f)$ (at $m \ge 1/R(f)$ the agent is indifferent or rejects), so $n < 1/R(f)$ and $j$ accepts $f$ at every wealth. Conversely, by positive homogeneity of $R$ there is $t > 0$ with $1/R(tg) = (m+n)/2$; $j$ accepts $tg$ and $i$ rejects it, so the converse relation fails.
    - $i$ accepts $g$ at wealth $0$ (as $m < \gamma$) and $Q(g) > Q(h)$, so duality says $j$ accepts $h$ at $0$. But $n > \eta$, so $j$ rejects $h$: a contradiction.
- *Ties.* If $Q(g) > Q(h)$ and $R(g) = R(h)$: for small $\varepsilon > 0$, $R(g + \varepsilon) < R(g) = R(h)$ by the shift step, and $Q(g + \varepsilon) > Q(h)$ by continuity of $Q$ ($g + \varepsilon \to g$ uniformly, with uniform bounds). So $(g + \varepsilon, h)$ is a reversed pair. If $Q(g) = Q(h)$ and $R(g) > R(h)$: $g + \varepsilon$ first-order dominates $g$, so $Q(g + \varepsilon) < Q(g) = Q(h)$, and $R(g + \varepsilon) > R(h)$ for small $\varepsilon$ by continuity of the shift. So $(h, g + \varepsilon)$ is a reversed pair.
- Hence, if $Q(g) > Q(h)$, then $R(g) < R(h)$ is a reversed pair and $R(g) = R(h)$ is the first tie, so $R(g) > R(h)$. If $R(g) > R(h)$, then $Q(g) < Q(h)$ makes $(h, g)$ a reversed pair and $Q(g) = Q(h)$ is the second tie, so $Q(g) > Q(h)$.

The proof uses continuity of $Q$ only along constant shifts $g + \varepsilon \to g$, and first-order monotonicity only for $g + \varepsilon$ versus $g$. The shift step is the page's own.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.C (first-order dominance and first-order monotonicity), Section V.D (continuity, with convergence in probability of uniformly bounded gambles), Section VI, Theorem D (p. 822); proof in Section X.M (p. 834), which refers to the proof of (12) in Section X.D (pp. 831–832). The source's first-order dominance is distributional: $g$ dominates $g^*$ if some gamble distributed like $g$ dominates $g^*$ surely (p. 818). The page assumes monotonicity only for sure dominance on a common probability space, a weaker hypothesis, so its theorem is at least as strong; the proof uses it only for $g + \varepsilon$ against $g$. As in the source, $Q$ is applied to gambles as random variables.
