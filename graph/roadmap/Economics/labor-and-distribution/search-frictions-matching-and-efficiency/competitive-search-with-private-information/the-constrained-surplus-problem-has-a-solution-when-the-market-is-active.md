
# The constrained surplus problem has a solution when the market is active

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), let $\mathcal F$ be the set of pairs $(\hat v, \theta)$ with $\hat v \ge -b$ and $\theta \in [0, \infty)$ that satisfy the free-entry condition $\varphi(\hat v, \theta) = k$, where

$$\varphi(\hat v, \theta) = \frac{m(\theta)}{\theta} F(\hat v)(y - \hat v - b)$$

with the page's convention $m(\theta)/\theta = m'(0)$ at $\theta = 0$. Let $J$ be the expected surplus

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (y - v - b)\, dF(v) + b - \theta k.$$

Assume the market is *active*: some $\hat v_0 \ge -b$ has $m'(0)\, F(\hat v_0)(y - \hat v_0 - b) > k$. Then:

1. $\mathcal F$ is nonempty and compact, and $J$ attains its maximum on $\mathcal F$;
2. every competitive search equilibrium posts at least one wage, that is $W \ne \emptyset$;
3. if moreover $m(\infty) = 1$, there is a competitive search equilibrium with exactly one posted wage.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): for a tightness on the free-entry curve.
- [Heine–Borel in proper metric spaces](../../../../Topology/metric-spaces/heine-borel.md): closed bounded subsets of $\mathbb R^2$ are compact.
- Mathlib's extreme value theorem `IsCompact.exists_isMaxOn` (`Mathlib/Topology/Order/Compact.lean`): a function continuous on a nonempty compact set with values in $\mathbb R$ attains its maximum there.
- [Solutions of the constrained surplus problem are competitive search equilibria](solutions-of-the-constrained-surplus-problem-are-equilibria.md): for part 3.

*Facts about $m$.* $m(0) = 0$, since $0 \le m(0) \le \min\{0, 1\}$. With $m'' < 0$ the ratio $m(\theta)/\theta$ is continuous and strictly decreasing on $[0, \infty)$, with value $m'(0)$ at $0$, and it tends to $0$ because $m \le 1$.

*Part 1, nonempty.* Put $c = F(\hat v_0)(y - \hat v_0 - b) > 0$ and $g(\theta) = c\, m(\theta)/\theta$. Then $g(0) > k$ and $g(T) < k$ for large $T$, so the intermediate value theorem gives $\theta_0$ with $g(\theta_0) = k$, and $(\hat v_0, \theta_0) \in \mathcal F$.

*Part 1, bounded.* On $\mathcal F$, $\varphi = k > 0$ forces $F(\hat v) > 0$ and $y - \hat v - b > 0$, so $\underline v \le \hat v < y - b$. If $\theta > 0$, then

$$\theta k = m(\theta) F(\hat v)(y - \hat v - b) \le y - \underline v - b,$$

because $m \le 1$ and $F \le 1$. So

$$\mathcal F \subseteq K = [\max\{\underline v, -b\}, y - b] \times [0, \bar\theta], \qquad \bar\theta = (y - \underline v - b)/k;$$

here $y - \underline v - b > 0$ by the model's assumption.

*Part 1, closed.* $F$ is continuous on $[\underline v, \infty)$: it is differentiable on $[\underline v, \bar v]$ and equal to $1$ on $[\bar v, \infty)$. So $\varphi$ is continuous on $K$, and $\mathcal F = \{(\hat v, \theta) \in K : \varphi(\hat v, \theta) = k\}$ is closed in $\mathbb R^2$. Closed and bounded, it is compact by Heine–Borel.

*Part 1, maximum.* $J$ is continuous on $K$: $m$ is continuous, and $\hat v \mapsto \int_{\underline v}^{\hat v} (y - v - b)\, dF(v)$ is continuous on $[\underline v, \infty)$ because $F$ is continuous there. The extreme value theorem gives a maximizer on $\mathcal F$.

*Part 2.* Suppose $W = \emptyset$. Then $U = b$. Put $w_0 = \hat v_0 + b \ge 0$; by optimal acceptance $\hat V(w_0) = \hat v_0$. We may take $\hat v_0 > \underline v$: the map $\hat v \mapsto m'(0) F(\hat v)(y - \hat v - b)$ is right-continuous because $F$ is, so if activity holds at $\hat v_0 = \underline v$ it also holds at some $\hat v_0 \in (\underline v, y - b)$, which is still at least $-b$. As $F$ is continuous at $\hat v_0 > \underline v$, the point $\hat v_0$ carries no mass, so the mass $F(\hat v_0) > 0$ lies in $[\underline v, \hat v_0)$, where $\hat v_0 - v > 0$. Hence $A = \int_{\underline v}^{\hat v_0} (\hat v_0 - v)\, dF(v) > 0$. Optimal application at $w_0$ reads $b \ge m(\Theta(w_0)) A + b$. Two cases:

- $m(\Theta(w_0)) = 1$: this gives $0 \ge A$, which is impossible.
- $m(\Theta(w_0)) < 1$: equality holds, so $m(\Theta(w_0)) = 0$ and $\Theta(w_0) = 0$. Profit maximization at $w_0$ then reads $m'(0) F(\hat v_0)(y - w_0) - k \le 0$, which contradicts the activity assumption.

*Part 3.* With $m(\infty) = 1$, a maximizer from part 1 gives an equilibrium with $W = \{\hat v^* + b\}$ by the page on solutions of the constrained surplus problem.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): the proof of Proposition 1 in the Appendix, Step 3, first paragraph (existence). The source states that problem (P1), with the free-entry condition (2), has a solution and that its constraint set is compact and nonempty. This page states the same conclusions under the activity condition, with the ratio $m(\theta)/\theta$ equal to its limit $m'(0)$ at $\theta = 0$, and parts 2 and 3 as instances of the source's Proposition 1 under that condition; the proofs are written out on this page.
