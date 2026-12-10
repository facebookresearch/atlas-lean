# The Aumann–Serrano riskiness index and its axiomatic characterization

*Setting.* A *utility function* is a function $u : \mathbb{R} \to \mathbb{R}$ that is strictly increasing, strictly concave and twice continuously differentiable; an *agent* is identified with a utility function. A *gamble* is a real random variable $g$ taking finitely many values, each with positive probability, at least one of them negative, with $\mathbb{E}[g] > 0$. An agent $u$ *accepts* $g$ at wealth $w \in \mathbb{R}$ when $\mathbb{E}[u(w + g)] > u(w)$, and rejects it otherwise. Agent $i$ is *uniformly no less risk-averse* than agent $j$ when, whenever $i$ accepts a gamble at some wealth, $j$ accepts that gamble at every wealth; $i$ is *uniformly more risk-averse* than $j$, written $i \rhd j$, when this holds and the converse relation fails. An *index* is a function $Q$ from gambles to the positive reals. It satisfies

- *duality* when for all gambles $g, h$, all agents $i, j$ and all wealth levels $w$: if $i \rhd j$, $i$ accepts $g$ at $w$, and $Q(g) > Q(h)$, then $j$ accepts $h$ at $w$;
- *positive homogeneity* when $Q(tg) = t\,Q(g)$ for every gamble $g$ and every real $t > 0$.

**Theorem.** For every gamble $g$ there is a unique real number $R(g) > 0$ with

$$\mathbb{E}\big[e^{-g/R(g)}\big] = 1.$$

The index $R$ satisfies duality and positive homogeneity, and every index that satisfies both is a positive constant multiple of $R$. $R(g)$ is called the *riskiness* of $g$.

## Depends on

None.

## Proof depends on

- [Comparative risk aversion through Arrow–Pratt coefficients](comparative-risk-aversion-by-arrow-pratt-coefficients.md)
- [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md)
- [CARA (exponential) utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md)
- [CARA utility has constant absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion-cara-utility.md)

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section III: the definitions of utility function, gamble (with footnote 3, finitely many values each with positive probability), acceptance, uniform comparisons of risk aversion, index, the duality and positive-homogeneity axioms, and Theorem A with equation (3.1). The proof of Theorem A (Section X.A–D) uses CARA utilities $(1 - e^{-ax})/a$, the comparison of utilities with ordered Arrow–Pratt coefficients (Lemma 2, Corollary 3), the characterization (4.1.1)–(4.1.2) of comparisons of risk aversion by Arrow–Pratt coefficients (stated on its own page in this card), and the convexity of $a \mapsto \mathbb E[e^{-ag}]$ with the intermediate value theorem for the root of $\mathbb E[e^{-ag}] = 1$.
