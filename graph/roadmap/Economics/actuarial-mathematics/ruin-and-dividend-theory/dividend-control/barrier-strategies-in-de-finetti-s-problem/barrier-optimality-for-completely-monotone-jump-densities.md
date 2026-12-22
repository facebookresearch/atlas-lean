# Optimality of the barrier strategy for completely monotone jump densities

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with Lévy measure $\nu$ and discount rate $q > 0$, suppose the jumps have a completely monotone density: $\nu(dx) = \mu(-x)\,dx$ on $(-\infty, 0)$, where $\mu : (0, \infty) \to [0, \infty)$ has derivatives of all orders with $(-1)^n \mu^{(n)}(y) \ge 0$ for $n = 0, 1, 2, \dots$. Suppose moreover that $X$ has paths of unbounded variation or that $\int_0^\infty \mu(y)\, dy < \infty$. Then the derivative of the [$q$-scale function](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) $W^{(q)}$ is strictly convex on $(0, \infty)$ for every $q > 0$ (without the extra hypothesis), and the barrier strategy at the [optimal barrier level](optimal-barrier-level.md) $a^*$ is an optimal dividend strategy: $v_{a^*} = v^*$. The page assumes that $X$ has paths of unbounded variation or $\int_0^\infty \mu(y)\, dy < \infty$.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): strategies, $v_a$ and $v^*$.
- [Scale functions of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.
- [Optimal barrier level](optimal-barrier-level.md): $a^*$.

## Proof depends on

- [Barrier strategies are admissible](barrier-strategies-are-admissible.md): $\pi_{a^*}$ is admissible.
- [Monotone scale-function derivative makes the best barrier optimal](monotone-scale-derivative-makes-the-barrier-optimal.md): its four hypotheses on $W^{(q)}$ hold. First, the sufficient smoothness of $W^{(q)}$: the source's proof of Theorem 3 (Section 5) computes $W^{(q)\prime\prime\prime}$ on $(0, \infty)$ from a representation of $W^{(q)}$ and, in its last sentence, states that $W^{(q)}$ is infinitely differentiable before it applies Theorem 2. Second, the limit $W^{(q)\prime}(0)$ exists in $(0, \infty]$, by the next two items. Third and fourth, $a^*$ is finite and attained and $W^{(q)\prime}$ is nondecreasing on $[a^*, \infty)$, by the last item.
- [Initial value of the derivative of the scale function](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/initial-value-of-the-derivative-of-the-scale-function.md) and [mean value theorem](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the derivative from the right of $W^{(q)}$ at $0$ is positive or $+\infty$ in each of the three cases of the first page, as $q > 0$; by the mean value theorem on $[0, h]$ for small $h > 0$ it equals the limit $W^{(q)\prime}(0)$, which exists by the next item, so the limit lies in $(0, \infty]$.
- [Strict convexity of the $q$-scale derivative for completely monotone jump densities](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/strict-convexity-of-the-q-scale-derivative-for-completely-monotone-jump-densities.md): $W^{(q)\prime}$ is strictly decreasing on $(0, a_0)$ and strictly increasing on $(a_0, \infty)$ for some $a_0 \in [0, \infty)$, so it is monotone near $0$ and the limit $W^{(q)\prime}(0)$ exists, finite or infinite, and $a_0$ is the unique minimizer of $W^{(q)\prime}$ on $[0, \infty)$ (with $W^{(q)\prime}(0)$ read as the limit), hence $a^* = a_0$ is finite and attained, and $W^{(q)\prime}$ is nondecreasing on $[a^*, \infty)$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Theorem 3 with its proof (the source writes $\nu$ for the law of the jump sizes of $-X$, carried by $(0, \infty)$).
