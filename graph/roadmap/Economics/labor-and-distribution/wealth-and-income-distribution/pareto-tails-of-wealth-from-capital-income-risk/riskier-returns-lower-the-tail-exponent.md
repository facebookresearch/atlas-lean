
# Riskier returns lower the tail exponent

Let $a \colon I \to (0, \infty)$ be convex on an interval $I$, and let $r$ and $r'$ be $I$-valued random variables such that $r'$ is riskier than $r$ in the convex order: $\mathbb E[g(r')] \ge \mathbb E[g(r)]$ for every convex $g \colon I \to \mathbb R$ for which both expectations exist. Suppose that $\alpha = a(r)$ and $\alpha' = a(r')$ both satisfy the hypotheses of [the tail exponent equation](the-tail-exponent-equation-has-a-unique-positive-root.md), with roots $\mu$ and $\mu'$. If $\mu \ge 1$, then $\mu' \le \mu$.

## Expansion

Statement prerequisites:

- [The tail exponent equation has a unique positive root](the-tail-exponent-equation-has-a-unique-positive-root.md)

Proof prerequisites:

- [The tail exponent equation has a unique positive root](the-tail-exponent-equation-has-a-unique-positive-root.md): the sign of $\mathbb E[\alpha'^s] - 1$ on either side of $\mu'$.

For $\mu \ge 1$, the map $x \mapsto x^\mu$ is convex and nondecreasing on $(0, \infty)$. Composed with the convex $a$, it gives the convex function $g = a^\mu$ on $I$. Its expectations under $r$ and $r'$ are finite by hypothesis. So

$$\mathbb E[\alpha'^{\mu}] = \mathbb E[g(r')] \ge \mathbb E[g(r)] = \mathbb E[\alpha^\mu] = 1.$$

Since $\mathbb E[\alpha'^{s}] < 1$ for $0 < s < \mu'$, the exponent $\mu$ is not in $(0, \mu')$, so $\mu' \le \mu$.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy in economies with finitely lived agents", *Econometrica* 79(1):123–157, 2011, <https://doi.org/10.3982/ECTA8416> (version read: the typeset journal article): Section 4.1, Proposition 1, and its proof in Appendix B, for i.i.d. returns with $\alpha(r)$ convex. The source states the comparison under second-order stochastic dominance; this page states it for the convex order, a riskier return with the same mean, which is the comparison the argument uses.
