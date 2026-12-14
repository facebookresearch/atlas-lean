# Littlestone's Winnow mistake bound $\alpha k(\log_\alpha\theta + 1) + n/\theta$

Let every example of a finite sequence over $\{0,1\}^n$ be labelled by a [monotone disjunction](monotone-disjunction.md) of $k$ variables. If $\alpha > 1$ and $\alpha\theta \ge 1$, then [WINNOW1](winnow1-algorithm.md) with promotion factor $\alpha$ and threshold $\theta$ (positive, as $\alpha\theta \ge 1$ implies), with either fixed tie bit (predicting $0$ or $1$ at equality), makes at most

$$
\alpha k\left(\log_\alpha \theta + 1\right) + \frac{n}{\theta}
$$

[mistakes](../mistakes.md), independent of the sequence length. Specializations: for $n \ge 1$, $\alpha = 2, \theta = n$ gives at most $2k(\log_2 n + 1) + 1$; for $1 \le k \le n$, $\alpha = 2, \theta = n/k$ gives at most $2k\log_2(n/k) + 3k$.

## Sources

- Nick Littlestone, "Learning Quickly When Irrelevant Attributes Abound: A New Linear-Threshold Algorithm", Machine Learning 2(4) (1988) 285–318, Section 5, Theorem 7 (WINNOW1, Algorithm 3), and the example $\alpha = 2$, $\theta = n$ after it; the specialization $\theta = n/k$ is derived here.
