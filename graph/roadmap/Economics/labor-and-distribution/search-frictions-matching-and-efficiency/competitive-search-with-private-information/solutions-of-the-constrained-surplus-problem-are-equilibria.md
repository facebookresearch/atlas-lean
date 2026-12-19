
# Solutions of the constrained surplus problem are competitive search equilibria

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), assume that $m(\infty) = \lim_{\theta \to \infty} m(\theta) = 1$, and write $\mathcal F$ the set of pairs $(\hat v, \theta)$ with $\hat v \ge -b$ and $\theta \in [0, \infty)$ that satisfy the free-entry condition $\frac{m(\theta)}{\theta} F(\hat v)(y - \hat v - b) = k$, with the page's convention at $\theta = 0$, and $J$ the expected surplus

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (y - v - b)\, dF(v) + b - \theta k.$$

Let $(\hat v^*, \theta^*) \in \mathcal F$ maximize $J$ on $\mathcal F$, and put $w^* = \hat v^* + b$, $U = J(\hat v^*, \theta^*)$ and, for $w \ge 0$, $A(w) = \int_{\underline v}^{w - b} (w - b - v)\, dF(v)$. Define $\hat V(w) = w - b$, $\Theta(w^*) = \theta^*$, and for $w \ne w^*$ let $\Theta(w)$ be the least $\theta \in [0, \infty)$ with $m(\theta) A(w) = U - b$ if there is one, and $\Theta(w) = \infty$ otherwise. Then $(\{w^*\}, \hat V, \Theta, U)$ is a competitive search equilibrium.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): used twice below for continuous functions of $\theta$ on a closed interval.

Two facts about $m$ are used. First, $m(0) = 0$, because $0 \le m(0) \le \min\{0, 1\}$; with $m'' < 0$, the ratio $m(\theta)/\theta$ is then strictly decreasing on $[0, \infty)$ (with value $m'(0)$ at $0$, since $m(\theta) < m'(0)\theta$ for $\theta > 0$), continuous there, and tends to $0$ as $\theta \to \infty$ because $m \le 1$. Second, $m$ is strictly increasing, so $m(\theta) < m(\infty) \le 1$ for every finite $\theta$. On $\mathcal F$ the free-entry condition gives $m(\theta) F(\hat v)(y - \hat v - b) = \theta k$ (both sides vanish at $\theta = 0$), hence the identity

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (\hat v - v)\, dF(v) + b,$$

the expected utility of a worker who searches for the wage $w = \hat v + b$ when the cutoff is $\hat v$. *Acceptance* holds by construction, and $U = m(\theta^*) A(w^*) + b \ge b \ge 0$. *Application.* $U = m(\theta^*) A(w^*) + b$ by the identity, so the maximum over $W = \{w^*\}$ is $U$, and equality holds at $w^*$. For $w \ne w^*$ with $\Theta(w)$ finite, equality holds by construction. If $\Theta(w) = \infty$, then $m(\Theta(w)) = 1$, so only the inequality $U \ge A(w) + b$ is required. It holds: $U \ge b$ (since $A(w^*) \ge 0$), so if $U - b < A(w)$, then $A(w) > 0$, and because $m(\theta) A(w) \to A(w)$, the intermediate value theorem on $[0, T]$ for large $T$ would give a finite solution. *Profit maximization.* At $w^*$ equality is the free-entry condition. Suppose that at some $w \ne w^*$, $g(\theta) = \frac{m(\theta)}{\theta} F(w - b)(y - w)$ satisfies $g(\Theta(w)) > k$. Then $\Theta(w)$ is finite, since $g(\infty) = 0$, and $F(w - b)(y - w) > 0$, so $w - b > \underline v$ and $A(w) > 0$. As $g$ is continuous, strictly decreasing and tends to $0$, the intermediate value theorem gives $\theta' > \Theta(w)$ with $g(\theta') = k$. So $(w - b, \theta') \in \mathcal F$, and by the identity $J(w - b, \theta') = m(\theta') A(w) + b > m(\Theta(w)) A(w) + b = U$, contradicting the maximality of $(\hat v^*, \theta^*)$.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): the proof of Proposition 1 in the Appendix, Step 2. The source sets the tightness to $0$ for wages at which the indifference equation has no solution; this page sets it to $\infty$ there and assumes $m(\infty) = 1$. The source's example $m(\theta) = 1 - e^{-\theta}$ (its footnote 7) has $m(\infty) = 1$.
