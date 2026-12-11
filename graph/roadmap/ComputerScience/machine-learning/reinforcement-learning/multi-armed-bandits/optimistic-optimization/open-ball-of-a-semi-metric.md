# Open ball of a semi-metric

Let $\ell$ be a [semi-metric](semi-metric.md) on a set $\mathcal X$. For $x \in \mathcal X$ and a real number $r$,
the *$\ell$-ball* of radius $r$ centered at $x$ is the open ball

$$
B_\ell(x, r) = \{y \in \mathcal X : \ell(x, y) < r\}.
$$

The sources use positive radii only, the special case $r > 0$.

Balls are open, as are the $\ell$-open balls of a dissimilarity in the paper on X-armed bandits; a semi-metric is a
special case of a dissimilarity, as it is nonnegative and vanishes on the diagonal. The papers on DOO and SOO use
$\ell$-balls without saying whether they are open or closed.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.1, the $\ell$-open ball of radius $\varepsilon > 0$
  defined after Definition 2.
- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Assumption 4 and Definition 1, which use $\ell$-balls.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.2.2, Assumption 4, and Section 3.3.1, Definition 3.1, which use
  $\ell$-balls.
