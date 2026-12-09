# Optimality of the barrier strategy for completely monotone jump densities

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with Lévy measure $\nu$ and discount rate $q > 0$, suppose the jumps have a completely monotone density: $\nu(dx) = \mu(-x)\,dx$ on $(-\infty, 0)$, where $\mu : (0, \infty) \to [0, \infty)$ has derivatives of all orders with $(-1)^n \mu^{(n)}(y) \ge 0$ for $n = 0, 1, 2, \dots$. Suppose moreover that $X$ has paths of unbounded variation or that $\int_0^\infty \mu(y)\, dy < \infty$. Then the derivative of the [$q$-scale function](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) $W^{(q)}$ is strictly convex on $(0, \infty)$ for every $q > 0$ (without the extra hypothesis), and the barrier strategy at the [optimal barrier level](optimal-barrier-level.md) $a^*$ is an optimal dividend strategy: $v_{a^*} = v^*$. The page assumes that $X$ has paths of unbounded variation or $\int_0^\infty \mu(y)\, dy < \infty$.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): strategies, $v_a$ and $v^*$.
- [Scale functions of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.
- [Optimal barrier level](optimal-barrier-level.md): $a^*$.

## Proof depends on

- [Barrier strategies are admissible](barrier-strategies-are-admissible.md): $\pi_{a^*}$ is admissible.
- [Monotone scale-function derivative makes the best barrier optimal](monotone-scale-derivative-makes-the-barrier-optimal.md): its hypotheses, $a^*$ finite and attained and $W^{(q)\prime}$ nondecreasing on $[a^*, \infty)$, hold by the next item.
- [Strict convexity of the $q$-scale derivative for completely monotone jump densities](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/strict-convexity-of-the-q-scale-derivative-for-completely-monotone-jump-densities.md): $W^{(q)\prime}$ is strictly decreasing on $(0, a_0)$ and strictly increasing on $(a_0, \infty)$ for some $a_0 \in [0, \infty)$, so $a_0$ is the unique minimizer of $W^{(q)\prime}$ on $[0, \infty)$ (with $W^{(q)\prime}(0)$ read as the limit), hence $a^* = a_0$ is finite and attained, and $W^{(q)\prime}$ is nondecreasing on $[a^*, \infty)$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Theorem 3 with its proof (the source writes $\nu$ for the law of the jump sizes of $-X$, carried by $(0, \infty)$).
