# Online convex optimization with bandit feedback via one-point gradient estimates

Flaxman, Kalai and McMahan showed that online gradient descent driven by a one-point randomized gradient estimate achieves regret of order T to the three quarters for adversarial bandit convex optimization.

**Theorem (Flaxman–Kalai–McMahan, 2005).** Let $S \subset \mathbb{R}^d$ be a compact convex set with $rB \subseteq S \subseteq RB$ for some $0 < r \le R$, where $B$ is the closed unit ball. An oblivious adversary chooses convex functions $c_1, \ldots, c_T : S \to [-C, C]$. In round $t$ the learner plays $y_t \in S$ and observes only $c_t(y_t)$. For $0 < \delta < r$ and $\alpha = \delta/r$, the algorithm keeps $x_t \in (1 - \alpha)S$, plays $y_t = x_t + \delta u_t$ for $u_t$ uniform on the unit sphere (so $y_t \in S$), and updates $x_{t+1} = \Pi_{(1-\alpha)S}\bigl(x_t - \nu\,\frac{d}{\delta}c_t(y_t)u_t\bigr)$. With suitable $\nu$, $\delta$ and $\alpha$, for every $x \in S$,

$$
\mathbb{E}\sum_{t=1}^T c_t(y_t) - \sum_{t=1}^T c_t(x) \le 6\,C\,d\,\sqrt{\frac Rr}\,T^{3/4}
$$

for $T \ge (3Rd/(2r))^2$. If moreover each $c_t$ is $L$-Lipschitz, the regret is at most $2T^{3/4}\sqrt{3RdC(L + C/r)}$ for sufficiently large $T$.

## Expansion

For the smoothed function $\hat c_t(x) = \mathbb{E}_{v \in B}c_t(x + \delta v)$, defined on $(1 - \alpha)S$ because $x + \delta B \subseteq S$ there, one has $\nabla\hat c_t(x) = \frac{d}{\delta}\mathbb{E}_{u \in \partial B}[c_t(x + \delta u)u]$, so $\frac d\delta c_t(y_t)u_t$ is an unbiased gradient estimate of $\hat c_t$ at $x_t$ with norm at most $dC/\delta$. Zinkevich's online gradient descent bound applied to $\hat c_t$ over $(1 - \alpha)S$ gives regret $O(R^2/\nu + \nu(dC/\delta)^2T)$ against points of $(1-\alpha)S$. The losses actually charged are $c_t(y_t)$, which differ from $\hat c_t(x_t)$ in expectation by at most the smoothing error, controlled by $\delta$ via convexity and boundedness, and comparison with $x \in S$ costs the shrinkage $(1 - \alpha)$. Balancing $\nu$, $\delta$ and $\alpha$ gives $T^{3/4}$.

Key unstated prerequisites needed before this node is ready for formalization:

- The smoothed function $\hat c_t$ and the one-point gradient identity via the divergence theorem.
- Zinkevich's online gradient descent regret bound with projections.
- Charging regret at the played points $y_t$ and the shrinkage of the feasible set.

## Depends on

- [Zinkevich's regret bound for projected online gradient descent](../../../online-learning-and-boosting/online-convex-optimization-algorithms/zinkevich-ogd-regret-bound.md)

## Proof depends on

- [Zinkevich's regret bound for projected online gradient descent](../../../online-learning-and-boosting/online-convex-optimization-algorithms/zinkevich-ogd-regret-bound.md)

## Sources

- A. D. Flaxman, A. T. Kalai and H. B. McMahan, "Online convex optimization in the bandit setting: gradient descent without a gradient", Proceedings of the 16th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2005), 385–394, [ACM Digital Library](https://dl.acm.org/doi/10.5555/1070432.1070486) (main theorems for bounded and Lipschitz losses; author version [arXiv:cs/0408007](https://arxiv.org/abs/cs/0408007)).
