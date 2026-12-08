
# An inactive market has no equilibrium that posts a wage

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), assume the market is *strictly inactive*: every $\hat v \ge -b$ has

$$m'(0)\, F(\hat v)(y - \hat v - b) < k.$$

For $w \ge 0$ write $A(w) = \int_{\underline v}^{w - b} (w - b - v)\, dF(v)$. Then:

1. no competitive search equilibrium posts a wage, that is $W = \emptyset$ in every equilibrium;
2. the tuple with no posted wage, $W = \emptyset$, cutoff $\hat V(w) = w - b$, tightness $\Theta(w) = 0$ for every $w \ge 0$ and utility $U = b$ is a competitive search equilibrium;
3. every competitive search equilibrium has $U = b$ and $\Theta(w) = 0$ at every wage $w$ with $A(w) > 0$.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

- [Every static competitive search equilibrium solves the constrained surplus problem](every-static-equilibrium-solves-the-constrained-surplus-problem.md): a posted wage $w^*$ gives a finite $\theta^* = \Theta(w^*)$ with $(\hat v^*, \theta^*)$ on the free-entry curve, where $\hat v^* = w^* - b \ge -b$.

*Facts about $m$.* $m(0) = 0$, since $0 \le m(0) \le \min\{0, 1\}$. With $m'' < 0$, $m(\theta) < m'(0)\theta$ for $\theta > 0$. Also $m$ is strictly increasing, so $m(\theta) > 0$ for $\theta > 0$ and $m(\infty) > 0$.

*Part 1.* Suppose $w^* \in W$, and put $c = F(\hat v^*)(y - \hat v^* - b)$. Free entry says $\frac{m(\theta^*)}{\theta^*} c = k > 0$, with the ratio equal to $m'(0)$ at $\theta^* = 0$. So $c > 0$, and then $k \le m'(0) c < k$, a contradiction.

*Part 2.* Acceptance holds by construction, and $U = b \ge 0$ is the value the definition requires when $W$ is empty. For every $w \ge 0$:

- optimal application holds with equality, because $m(0) A(w) + b = b = U$;
- profit maximization holds, because $m'(0) F(w - b)(y - w) - k < 0$ by strict inactivity at $\hat v = w - b \ge -b$.

*Part 3.* By part 1, $W = \emptyset$, so $U = b$. Take $w$ with $A(w) > 0$; optimal application reads $b \ge m(\Theta(w)) A(w) + b$. If $m(\Theta(w)) = 1$, this gives $A(w) \le 0$, which is impossible. Otherwise equality holds, so $m(\Theta(w)) A(w) = 0$ and $m(\Theta(w)) = 0$, which forces $\Theta(w) = 0$ because $m$ vanishes only at $0$ and $m(\infty) > 0$.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): Definition 1 and Proposition 1. The source does not treat a market in which no wage is profitable. This page reads the free-entry condition in the divided form (2) with the ratio equal to $m'(0)$ at $\theta = 0$. The boundary case, where $m'(0) F(\hat v)(y - \hat v - b) \le k$ for every $\hat v \ge -b$ with equality for some $\hat v$, is not covered: there a wage with zero tightness can satisfy free entry.
