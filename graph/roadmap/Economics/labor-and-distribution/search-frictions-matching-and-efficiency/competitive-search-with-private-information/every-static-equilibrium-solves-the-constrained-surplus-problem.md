
# Every static competitive search equilibrium solves the constrained surplus problem

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), write $\mathcal F$ the set of pairs $(\hat v, \theta)$ with $\hat v \ge -b$ and $\theta \in [0, \infty)$ that satisfy the free-entry condition $\frac{m(\theta)}{\theta} F(\hat v)(y - \hat v - b) = k$, with the page's convention at $\theta = 0$, and $J$ the expected surplus

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (y - v - b)\, dF(v) + b - \theta k.$$

Take any competitive search equilibrium $(W, \hat V, \Theta, U)$ and any $w^* \in W$, and put $\hat v^* = \hat V(w^*)$ and $\theta^* = \Theta(w^*)$. Then $\theta^*$ is finite, $\hat v^* = w^* - b$, $(\hat v^*, \theta^*) \in \mathcal F$, $U = J(\hat v^*, \theta^*)$, and $J(\hat v^*, \theta^*) \ge J(\hat v, \theta)$ for every $(\hat v, \theta) \in \mathcal F$.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

The proof cites no outside theorem. Two facts about $m$ are used. First, $m(0) = 0$, because $0 \le m(0) \le \min\{0, 1\}$; with $m'' < 0$, the ratio $m(\theta)/\theta$ is then strictly decreasing on $[0, \infty)$ (with value $m'(0)$ at $0$, since $m(\theta) < m'(0)\theta$ for $\theta > 0$), continuous there, and tends to $0$ as $\theta \to \infty$ because $m \le 1$. Second, $m$ is strictly increasing, so $m(\theta) < m(\infty) \le 1$ for every finite $\theta$. On $\mathcal F$ the free-entry condition gives $m(\theta) F(\hat v)(y - \hat v - b) = \theta k$ (both sides vanish at $\theta = 0$), hence the identity

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (\hat v - v)\, dF(v) + b,$$

the expected utility of a worker who searches for the wage $w = \hat v + b$ when the cutoff is $\hat v$. *Membership.* Optimal acceptance gives $\hat v^* = w^* - b \ge -b$. Profit maximization holds with equality at $w^*$, and its left side is $-k \ne 0$ at $\theta^* = \infty$, so $\theta^*$ is finite and $(\hat v^*, \theta^*) \in \mathcal F$. *Value.* Since $m(\theta^*) < 1$, optimal application holds with equality at $w^*$, so

$$U = m(\theta^*) \int_{\underline v}^{\hat v^*} (\hat v^* - v)\, dF(v) + b = J(\hat v^*, \theta^*).$$

*Maximality.* Suppose $(\hat v, \theta) \in \mathcal F$ has $J(\hat v, \theta) > U$, and put $w = \hat v + b \ge 0$ and $A = \int_{\underline v}^{\hat v} (\hat v - v)\, dF(v) \ge 0$. Optimal application at $w$, with $\hat V(w) = \hat v$, gives $m(\Theta(w)) A + b \le U < m(\theta) A + b$, so $A > 0$ and $m(\Theta(w)) < m(\theta)$. As $m$ is strictly increasing and $m(\theta) < m(\infty)$, this forces $\Theta(w) < \theta$, both finite, and so $m(\Theta(w))/\Theta(w) > m(\theta)/\theta$. The free-entry condition $\frac{m(\theta)}{\theta} F(\hat v)(y - w) = k > 0$ gives $F(\hat v)(y - w) > 0$, and then profit maximization at $w$ gives the contradiction

$$k = \frac{m(\theta)}{\theta} F(\hat v)(y - w) < \frac{m(\Theta(w))}{\Theta(w)} F(\hat v)(y - w) \le k.$$

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): the proof of Proposition 1 in the Appendix, Step 1, and problem (P1) with constraint (2). This page states the domain of the problem explicitly ($\hat v \ge -b$, so that $w = \hat v + b$ is a wage, and finite $\theta \ge 0$).
