# Riskiness respects first- and second-order stochastic dominance

*Setting.* Gambles and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md); $R(g)$ depends only on the distribution of $g$. For gambles $g$ and $g^*$:

- $g$ *first-order dominates* $g^*$ if there is a random variable $\tilde g$, distributed like $g$ and defined on one probability space with $g^*$, such that $\tilde g \ge g^*$ surely and $\tilde g > g^*$ with positive probability;
- $g$ *second-order dominates* $g^*$ if there are random variables $\tilde g$ and $\varepsilon$ on one probability space, each taking finitely many values, with $\tilde g$ distributed like $g$, $\mathbb E[\varepsilon \mid \tilde g] = 0$, $\varepsilon \ne 0$ with positive probability, and $\tilde g + \varepsilon$ distributed like $g^*$ ($g^*$ is obtained from $g$ by mean-preserving spreads).

**Proposition.** If $g$ first-order dominates $g^*$, or $g$ second-order dominates $g^*$, then $R(g) < R(g^*)$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

Write $f_g(a) = \mathbb E[e^{-a g}]$; as on the riskiness index page, $f_g < 1$ on $(0, 1/R(g))$ and $f_g > 1$ on $(1/R(g), \infty)$, so for $a > 0$, $f_g(a) < 1$ implies $a < 1/R(g)$. It suffices to show $f_g(a) < f_{g^*}(a)$ for every $a > 0$: then at $a^* = 1/R(g^*)$, $f_g(a^*) < f_{g^*}(a^*) = 1$, so $1/R(g^*) < 1/R(g)$.

1. *First order.* With $\tilde g$ as in the definition, $e^{-a\tilde g} \le e^{-a g^*}$ surely, strictly on an event of positive probability, since $x \mapsto e^{-ax}$ is strictly decreasing for $a > 0$. Taking expectations,

    $$f_g(a) = \mathbb E[e^{-a\tilde g}] < \mathbb E[e^{-a g^*}] = f_{g^*}(a).$$

2. *Second order.* Condition on each value $x$ of $\tilde g$ (each has positive probability). Given $\tilde g = x$, $\varepsilon$ has mean $0$. Using $e^y \ge 1 + y$ for every real $y$, with equality only at $y = 0$ (the derivative $e^y - 1$ of $e^y - 1 - y$ is negative for $y < 0$ and positive for $y > 0$, so its minimum $0$ is attained only at $0$) with $y = -a\varepsilon$,

    $$\mathbb E[e^{-a(x+\varepsilon)} \mid \tilde g = x] = e^{-ax}\,\mathbb E[e^{-a\varepsilon} \mid \tilde g = x] \ge e^{-ax}\,\mathbb E[1 - a\varepsilon \mid \tilde g = x] = e^{-ax},$$

    with strict inequality when $\varepsilon$ is not almost surely $0$ given $\tilde g = x$ (then $-a\varepsilon \ne 0$ with positive conditional probability, as $a > 0$), which happens for at least one $x$. Averaging over $x$,

    $$f_{g^*}(a) = \mathbb E[e^{-a(\tilde g + \varepsilon)}] > \mathbb E[e^{-a\tilde g}] = f_g(a).$$

The page's second-order definition is the source's "replacing some of $g$'s values with random variables whose mean is that value", written with finitely many values and at least one non-degenerate replacement.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.C (first- and second-order dominance, up to distribution; the riskiness index is monotonic in both senses), p. 818; proof in Section X.H (p. 833), using the shape of $a \mapsto \mathbb E[e^{-ag}]$ from the proof of Theorem A (Section X.D).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the strict convexity of the exponential on $\mathbb R$, which the page proves directly where it uses it: `strictConvexOn_exp`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean#L40.
