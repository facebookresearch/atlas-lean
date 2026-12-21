
# The static competitive search equilibrium is constrained efficient

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), assume $\underline v \ge -b$. Let $(W, \hat V, \Theta, U)$ be a competitive search equilibrium and $w^* \in W$, with cutoff $\hat v^* = w^* - b$ and tightness $\theta^* = \Theta(w^*)$. Then the allocation $(c, C^U, \hat v, \theta) = (w^*, b, \hat v^*, \theta^*)$ is a [constrained efficient allocation](constrained-efficient-allocation-in-the-static-economy.md): no feasible allocation gives workers a higher ex ante utility.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)
- [Constrained efficient allocation in the static economy](constrained-efficient-allocation-in-the-static-economy.md)

## Proof depends on

- [The static planner problem reduces to surplus maximization under a free-entry inequality](static-planner-problem-reduces-to-surplus-maximization.md): constrained efficiency of the allocation means that $(\hat v^*, \theta^*)$ maximizes the expected surplus $J$ over the free-entry inequality set $S$ and that the allocation binds the resource constraint; it binds by part 2 of that page, because $(\hat v^*, \theta^*)$ satisfies free entry with equality and the allocation has $C^U = b$, $c = \hat v^* + b$.
- [Every static competitive search equilibrium solves the constrained surplus problem](every-static-equilibrium-solves-the-constrained-surplus-problem.md): $\theta^*$ is finite, $(\hat v^*, \theta^*)$ lies in the set $\mathcal F$ of pairs with $\hat v \ge -b$ satisfying free entry with equality, and $J(\hat v^*, \theta^*) \ge J$ on $\mathcal F$.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): below.

*$J(\hat v^*, \theta^*) \ge J$ on $S$.* Take $(\hat v, \theta) \in S$, that is $m(\theta) F(\hat v)(y - \hat v - b) \ge \theta k$.

- If $\theta = 0$, then $J(\hat v, 0) = b$, which is at most $J(\hat v^*, \theta^*)$, because the identity on the Step 1 page gives

    $$J(\hat v^*, \theta^*) = m(\theta^*) \int_{\underline v}^{\hat v^*} (\hat v^* - v)\, dF(v) + b \ge b.$$

- If $\theta > 0$, then $m(\theta) > 0$, so $h(\hat v) \ge \theta k / m(\theta) > 0$ for $h(u) = F(u)(y - u - b)$. Hence $F(\hat v) > 0$ and $\hat v < y - b$, so $\hat v \ge \underline v \ge -b$. Since $F$ is continuous on $[\underline v, \infty)$, $h$ is continuous on $[\hat v, y - b]$ with $h(y - b) = 0$. The intermediate value theorem, applied to $-h$, gives $\hat v' \in [\hat v, y - b)$ with $h(\hat v') = \theta k / m(\theta)$. So $(\hat v', \theta) \in \mathcal F$, and

    $$J(\hat v', \theta) - J(\hat v, \theta) = m(\theta) \int_{(\hat v, \hat v']} (y - v - b)\, dF(v) \ge 0,$$

    because $y - v - b > 0$ for $v \le \hat v' < y - b$. So $J(\hat v, \theta) \le J(\hat v', \theta) \le J(\hat v^*, \theta^*)$.

So $(\hat v^*, \theta^*)$ maximizes $J$ over $S$, and the allocation is constrained efficient by the reduction page.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): Proposition 2 and the argument before it, and the proof of Lemma 1 in the Appendix (the equivalence of (P1) with the problem under (A2)). The hypothesis $\underline v \ge -b$ is this page's addition; it holds when $\underline v \ge 0$, and it keeps the cutoff found below a wage. The source's Lemma 1 argues from a first-order condition at an interior maximizer; the proof here instead raises the cutoff along the free-entry inequality at a fixed tightness, which needs no interiority.
