# Continuity, monotonicity and duality are each needed to characterize riskiness up to order

*Setting.* Gambles, agents, acceptance, $i \rhd j$, indices, duality and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md); first-order dominance, first-order monotonicity, continuity and ordinal equivalence are as on [the ordinal characterization page](riskiness-is-ordinally-characterized-by-continuity-monotonicity-and-duality.md), which shows that the three properties together force ordinal equivalence to $R$.

**Proposition.** Each of the three hypotheses is needed:

1. $Q_1 = \varphi \circ R$, with $\varphi(t) = t$ for $0 < t \le 1$, $\varphi(t) = 1$ for $1 \le t \le 2$ and $\varphi(t) = t - 1$ for $t \ge 2$, is continuous and satisfies duality, but is not first-order monotonic and not ordinally equivalent to $R$.
2. Let $A$ be a nonempty proper subset of the gambles of riskiness $1$, and put $Q_2(g) = R(g)$ if $R(g) < 1$ or $g \in A$, and $Q_2(g) = R(g) + 1$ otherwise. Then $Q_2$ is first-order monotonic and satisfies duality, but is not continuous and not ordinally equivalent to $R$.
3. Sarin's index $S(g) = \mathbb E[e^{-g}]$ is continuous and first-order monotonic, but violates duality, and is not ordinally equivalent to $R$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [Continuity, monotonicity and duality characterize riskiness up to order](riskiness-is-ordinally-characterized-by-continuity-monotonicity-and-duality.md)

## Proof depends on

- [Riskiness is continuous](riskiness-is-continuous.md)
- [Riskiness respects first- and second-order stochastic dominance](riskiness-respects-stochastic-dominance.md)
- [Riskiness satisfies duality with a weak comparison of riskiness](riskiness-satisfies-weak-duality.md)
- [Riskiness is the reciprocal of the indifferent CARA coefficient](riskiness-is-reciprocal-of-indifferent-cara-coefficient.md)

Facts used throughout. By positive homogeneity (riskiness index page), every positive number is the riskiness of some gamble, so there are many gambles of riskiness $1$ and $A$ exists. For a gamble $g$ and small $\varepsilon > 0$, $g \pm \varepsilon$ are gambles, $g + \varepsilon$ first-order dominates $g$ and $g$ first-order dominates $g - \varepsilon$; so $R(g + \varepsilon) < R(g) < R(g - \varepsilon)$ (dominance page), and $R(g \pm \varepsilon) \to R(g)$ as $\varepsilon \to 0$ (continuity page, uniform convergence).

1. *$Q_1$.* $\varphi$ is positive, continuous and nondecreasing, so $Q_1$ is continuous by the continuity page, and $Q_1(g) > Q_1(h)$ implies $R(g) > R(h)$, so duality of $R$ gives duality of $Q_1$. Take $g$ with $R(g) = 3/2$; for small $\varepsilon > 0$, $1 < R(g + \varepsilon) < 3/2$, so $Q_1(g + \varepsilon) = 1 = Q_1(g)$ although $g + \varepsilon$ first-order dominates $g$ and $R(g + \varepsilon) \ne R(g)$.
2. *$Q_2$.* Call $g$ *lower* if $Q_2(g) = R(g)$ and *upper* otherwise; an upper $g$ has $R(g) \ge 1$, a lower $g$ has $R(g) \le 1$.
    - First-order monotonic: if $g$ first-order dominates $g^*$, then $R(g) < R(g^*)$. If $g$ is lower, $Q_2(g) = R(g) < R(g^*) \le Q_2(g^*)$. If $g$ is upper, $R(g^*) > R(g) \ge 1$, so $g^*$ is upper and $Q_2(g) = R(g) + 1 < R(g^*) + 1 = Q_2(g^*)$.
    - Duality: if $Q_2(g) > Q_2(h)$ then $R(g) \ge R(h)$ (if $g$ is lower, $R(g) = Q_2(g) > Q_2(h) \ge R(h)$; if $g$ and $h$ are upper, subtract $1$; if $g$ is upper and $h$ lower, $R(g) \ge 1 \ge R(h)$). The weak duality page then gives: if $i \rhd j$ and $i$ accepts $g$ at $w$, $j$ accepts $h$ at $w$.
    - Not continuous: for $g \in A$, the gambles $g - 1/n$ (for large $n$) converge uniformly to $g$ and have $R(g - 1/n) > 1$, so $Q_2(g - 1/n) = R(g - 1/n) + 1 \to 2 \ne 1 = Q_2(g)$.
    - Not ordinally equivalent: for $g \in A$ and $h$ of riskiness $1$ outside $A$, $Q_2(h) = 2 > 1 = Q_2(g)$ while $R(g) = R(h)$.
3. *$S$.* $S$ is positive and depends only on the distribution.
    - Continuous: for uniformly bounded $g_n \to g$ in probability, $S(g_n) \to S(g)$ by step 1 of the continuity page's proof (at $a = 1$).
    - First-order monotonic: if a copy $\tilde g$ of $g$ has $\tilde g \ge g^*$ surely and $\tilde g > g^*$ with positive probability, then $e^{-\tilde g} \le e^{-g^*}$, strictly on that event, so $S(g) < S(g^*)$.
    - Violates duality: let $g = -1$ with probability $0.01$ and $g = 2$ with probability $0.99$ (a gamble: $\mathbb E[g] = 1.97$). Then $S(g) = 0.01e + 0.99e^{-2} > 0.16$ and $S(2g) = 0.01e^2 + 0.99e^{-4} < 0.1$, so $S(g) > S(2g)$. Let $a = 1/R(g)$ and let $i$, $j$ be CARA agents with coefficients $m = 5a/6$ and $n = 2a/3$. By the CARA page, a CARA agent with coefficient $\beta$ accepts a gamble $f$ (at every wealth) when $\beta < 1/R(f)$ and rejects it when $\beta > 1/R(f)$. So $i$ accepts $g$; and $1/R(2g) = a/2 < n$ (homogeneity), so $j$ rejects $2g$. Finally $i \rhd j$: if $i$ accepts $f$, then $m < 1/R(f)$, so $n < 1/R(f)$ and $j$ accepts $f$ at every wealth; and a gamble $f$ with $1/R(f) = 3a/4$ (homogeneity) is accepted by $j$ and rejected by $i$. Duality would require $j$ to accept $2g$.
    - Not ordinally equivalent: $S(g) > S(2g)$ while $R(g) < 2R(g) = R(2g)$.

The verifications are the page's own. For $Q_2$ the duality step needs duality of $R$ for gambles of equal riskiness, which the weak duality page provides.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section VI, statement (6.1), p. 822; proof in Section X.N, pp. 834–835 (the collapsed and torn indices); Sarin's index and the numerical example in Section VIII.D, p. 826.
