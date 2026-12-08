
# The static competitive search equilibrium exists, is unique and maximizes expected surplus

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), assume that $m(\infty) = \lim_{\theta \to \infty} m(\theta) = 1$ and that the market is active: some $\hat v_0 \ge -b$ has $m'(0) F(\hat v_0)(y - \hat v_0 - b) > k$. Activity is a restriction added on this page, not a clause of the source (see Sources). Then there is exactly one competitive search equilibrium. It posts a single wage, $W = \{ w^* \}$, and with $\hat v^* = \hat V(w^*)$ and $\theta^* = \Theta(w^*)$ the pair $(\hat v^*, \theta^*)$ is the unique solution of

$$\max_{\hat v, \theta}\ m(\theta) \int_{\underline v}^{\hat v} (y - v - b)\, dF(v) + b - \theta k \quad \text{subject to} \quad \frac{m(\theta)}{\theta} F(\hat v) (y - \hat v - b) = k,$$

over $\hat v \ge -b$ and $\theta \in [0, \infty)$, with the page's convention for $m(\theta)/\theta$ at $\theta = 0$, and $w^* = \hat v^* + b$.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

- [Every static competitive search equilibrium solves the constrained surplus problem](every-static-equilibrium-solves-the-constrained-surplus-problem.md): each posted wage $w$ of an equilibrium gives a maximizer $(w - b, \Theta(w))$ of $J$ on the free-entry curve, and $U$ is the maximum value.
- [The constrained surplus problem has a solution when the market is active](the-constrained-surplus-problem-has-a-solution-when-the-market-is-active.md): an equilibrium with one posted wage exists, and every equilibrium posts some wage.
- [The constrained surplus problem has at most one solution](the-constrained-surplus-problem-has-at-most-one-solution.md): under activity the maximizer is unique and its value exceeds $b$.

*Existence* is part 3 of the existence page. *The posted wage.* Every equilibrium has $W \ne \emptyset$ (existence page, part 2). Distinct posted wages would give distinct maximizers, so $W = \{w^*\}$, and $(\hat v^*, \theta^*) = (w^* - b, \Theta(w^*))$ is the unique maximizer. *The other components.* $U$ is the maximum value, and $U > b$; $\hat V(w) = w - b$ by optimal acceptance. For $w \ne w^*$ put $A(w) = \int_{\underline v}^{w - b} (w - b - v)\, dF(v)$; optimal application reads $U \ge m(\Theta(w)) A(w) + b$, with equality when $m(\Theta(w)) < 1$. Since $m$ is a continuous increasing bijection from $[0, \infty)$ onto $[0, 1)$, extended by $m(\infty) = 1$:

- if $A(w) > U - b$, equality must hold with $m(\Theta(w)) = (U - b)/A(w) < 1$, which determines $\Theta(w)$;
- if $A(w) \le U - b$, equality would need $m(\Theta(w)) \ge 1$ (or $U = b$ when $A(w) = 0$, which is excluded), so $m(\Theta(w)) = 1$ and $\Theta(w) = \infty$.

So every component of the equilibrium is determined, and the equilibrium is unique.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): Proposition 1 with problem (P1) and constraint (2), equations (3)–(5), and the proof of Proposition 1 in the Appendix (Steps 1–3). The hypotheses $m(\infty) = 1$ and market activity and the explicit domain of the problem are this page's additions. Activity excludes the boundary case in which $m'(0) F(\hat v)(y - \hat v - b) \le k$ for every $\hat v \ge -b$ with equality for some $\hat v$, which this page does not treat; the strictly inactive case is on [the page on inactive markets](an-inactive-market-has-no-equilibrium-that-posts-a-wage.md). The source proves uniqueness from a slope comparison of two curves at the solution; the uniqueness page used here shows the monotonicity of both curves on the whole range. The source states the free-entry condition in the divided form (2) and multiplies it out in (3); at $\theta = 0$ the product form holds for every $\hat v$, while this page reads the divided form with the ratio $m(\theta)/\theta$ equal to its limit $m'(0)$ at $\theta = 0$, which is the reading that the equilibrium's profit condition uses; the source's example $m(\theta) = 1 - e^{-\theta}$ satisfies the hypothesis.
