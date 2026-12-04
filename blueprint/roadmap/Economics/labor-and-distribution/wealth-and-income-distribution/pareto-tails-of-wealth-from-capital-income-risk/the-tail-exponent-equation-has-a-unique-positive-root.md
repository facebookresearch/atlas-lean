
# The tail exponent equation has a unique positive root

Let $\alpha$ be a random variable taking finitely many values, all positive, with $\mathbb E[\alpha] < 1$ and $\mathbb P(\alpha > 1) > 0$. Put $\varphi(s) = \mathbb E[\alpha^s]$. Then there is exactly one $\mu > 0$ with $\varphi(\mu) = 1$; moreover $\mu > 1$, and $\varphi(s) < 1$ for $0 < s < \mu$ while $\varphi(s) > 1$ for $s > \mu$.

## Depends on

None: the statement is about a random variable and its moments; it uses no other page of the graph.

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md): for a root of $\varphi - 1$.
- Mathlib (pinned), `MeasureTheory.tendsto_integral_of_dominated_convergence` and `MeasureTheory.tendsto_integral_filter_of_dominated_convergence` in `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`: dominated convergence.

*Moments.* Since $\alpha$ takes finitely many positive values, every moment $\mathbb E[\alpha^s]$ ($s \ge 0$) and $\mathbb E|\log \alpha|$ are finite, and Jensen's inequality gives $\mathbb E[\log \alpha] \le \log \mathbb E[\alpha] < 0$. Since $\varphi(1) = \mathbb E[\alpha] < 1$, the root found below exceeds $1$.

*Convexity and continuity.* For each outcome, $s \mapsto \alpha^s = e^{s \log \alpha}$ is convex, so $\varphi$ is convex and finite on $[0, \infty)$, hence continuous on $(0, \infty)$. At $0$, $\alpha^s \le 1 + \alpha$ for $s \in [0, 1]$, and dominated convergence gives $\varphi(s) \to \varphi(0) = 1$.

*Below $1$ near $0$.* For $s \in (0, 1]$, convexity of $s \mapsto \alpha^s$ gives $\log \alpha \le (\alpha^s - 1)/s \le \alpha - 1$, and $(\alpha^s - 1)/s \to \log \alpha$ as $s \to 0$. The bound $|\log \alpha| + |\alpha - 1|$ is integrable, so dominated convergence gives

$$\frac{\varphi(s) - 1}{s} \to \mathbb E[\log \alpha] < 0,$$

and $\varphi(s_0) < 1$ for some $s_0 > 0$.

*Growth.* Choose $\varepsilon > 0$ with $p = \mathbb P(\alpha > 1 + \varepsilon) > 0$; then $\varphi(s) \ge p\, (1 + \varepsilon)^s \to \infty$, so $\varphi(S) > 1$ for some $S > s_0$, and the intermediate value theorem on $[s_0, S]$ gives a root $\mu$.

*Uniqueness and signs.* Let $\mu$ be any positive root. By convexity, $\varphi \le 1$ on $[0, \mu]$. If $\varphi(s) \ge 1$ for some $s \in (0, \mu)$, then $\varphi$ attains its maximum over $[0, \mu]$ at an interior point, so the convex function $\varphi$ is constant on $[0, \mu]$, contradicting $\varphi(s_0) < 1$ for small $s_0$. So $\varphi < 1$ on $(0, \mu)$. If $\varphi(s) \le 1$ for some $s > \mu$, the same argument on $[0, s]$, with maximum $1$ attained at the interior point $\mu$, gives a contradiction. So $\varphi > 1$ beyond $\mu$, and in particular $\mu$ is the only positive root.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy in economies with finitely lived agents", *Econometrica* 79(1):123–157, 2011, <https://doi.org/10.3982/ECTA8416> (version read: the typeset journal article): Section 3.1, the condition $\mathbb E[\alpha^\mu] = 1$ for the tail exponent in the i.i.d. case after Theorem 1, and Appendix B, the proof of Theorem 1, parts (i) and (ii), with footnotes 57 and 58: in the i.i.d. case the dominant root $\lambda(A^\mu P)$ is $\mathbb E[\alpha^\mu]$, its logarithm is convex in $\mu$, the condition $\mathbb E[\alpha] < 1$ places the positive root above $1$, and a value of $\alpha$ above $1$ makes $\lambda(A^\mu P)$ tend to infinity. The signs of $\varphi - 1$ on either side of $\mu$ follow from that convexity.
