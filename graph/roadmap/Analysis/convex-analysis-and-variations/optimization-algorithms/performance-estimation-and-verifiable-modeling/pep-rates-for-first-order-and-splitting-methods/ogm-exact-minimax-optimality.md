# Exact minimax optimality of OGM over first-order methods

For every $N \ge 1$, $L > 0$, $R > 0$, and dimension $d \ge N + 1$, no black-box deterministic first-order method making $N$ gradient queries on $\mathcal{F}_{0, L}(\mathbb{R}^d)$ can achieve a worst-case suboptimality strictly smaller than the OGM bound $\frac{L R^2}{2\theta_N^2}$.

Let $L > 0$, $R > 0$, $N \ge 1$, and $d \ge N + 1$. For any deterministic black-box first-order method $\mathcal{M}$ producing an output $x_N$ after $N$ queries $(x_0, \dots, x_{N-1})$ to a first-order oracle (without requiring fixed linear steps), there exists a function $f \in \mathcal{F}_{0, L}(\mathbb{R}^d)$ with global minimizer $x_\star$ satisfying $\|x_0 - x_\star\| \le R$ such that

$$
f(x_N) - f(x_\star) \ge \frac{L R^2}{2 \theta_N^2},
$$

where $\theta_N$ is the terminal OGM parameter. Combining this lower bound with Kim and Fessler's upper bound proves that OGM achieves the **exact** (not merely up-to-constants) minimax information-based complexity of smooth convex minimization over $\mathcal{F}_{0, L}(\mathbb{R}^d)$ for all $d \ge N + 1$. Proof constructs an adversarial resisting oracle that reveals orthogonal gradient directions at each query so that the sampled data satisfy the exact $\mathcal{F}_{0, L}$ interpolation conditions with worst-case value $\frac{L R^2}{2\theta_N^2}$, and extends the finite transcript to $f \in \mathcal{F}_{0, L}(\mathbb{R}^d)$ via the smooth convex interpolation theorem.

## Depends on

- [Exact worst-case convergence rate of OGM beating Nesterov by a factor of two](ogm-exact-worst-case-rate.md)
- [Lower complexity bound for smooth convex minimisation](../../lower-complexity-bounds-for-first-order-methods/exists-lower-bound-smooth-convex.md)
- [The black-box first-order oracle model](../../lower-complexity-bounds-for-first-order-methods/black-box-first-order-oracle-model.md)

## Proof depends on

- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [Exact worst-case convergence rate of OGM beating Nesterov by a factor of two](ogm-exact-worst-case-rate.md)

## Sources

- Y. Drori, "The exact information-based complexity of smooth convex minimization," *Journal of Complexity* 39:1–16, 2017, Theorem 3, [doi:10.1016/j.jco.2016.11.001](https://doi.org/10.1016/j.jco.2016.11.001).
