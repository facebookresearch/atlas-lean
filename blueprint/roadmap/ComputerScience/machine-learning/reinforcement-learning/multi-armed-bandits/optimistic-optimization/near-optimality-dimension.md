# Near-optimality dimension

Let $\ell$ be a [semi-metric](semi-metric.md) on a set $\mathcal X$, let $f \colon \mathcal X \to \mathbb{R}$ attain its
maximum, and let $\eta > 0$. The *$\eta$-near-optimality dimension* of $f$ is defined when the set of real numbers
$d \ge 0$ for which some $\varepsilon_0 > 0$ and $C > 0$ satisfy the
[$\eta$-near-optimality condition up to $\varepsilon_0$](near-optimality-condition.md) for $f$ has a smallest element,
and it is then that smallest element.

As the source notes, it depends on $f$, on $\ell$ and on $\eta$. The loss bounds of [DOO](deterministic/loss-of-doo.md)
and [SOO](deterministic/loss-of-soo.md) are stated with the condition, for every pair $(d, C)$ that satisfies it, and do
not need a smallest $d$ to exist.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.2, Definition 1 (with $\eta = \nu$) and the remark
  after it.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3.1, Definition 3.1 and Remark 3.3.

## Depends on

- [Semi-metric](semi-metric.md)
- [Near-optimality condition](near-optimality-condition.md)
