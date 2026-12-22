# Monotone scale-function derivative makes the best barrier optimal

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$, paths of unbounded variation or a finite Lévy measure, and [$q$-scale function](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) $W^{(q)}$, suppose $W^{(q)}$ is [sufficiently smooth](sufficiently-smooth-functions.md), that $W^{(q)\prime}(0) = \lim_{x \downarrow 0} W^{(q)\prime}(x)$ exists in $(0, \infty]$, and let $a^*$ be the [optimal barrier level](optimal-barrier-level.md). Suppose $a^* < \infty$ and $W^{(q)\prime}(a^*) \le W^{(q)\prime}(x)$ for all $x \ge 0$. If

$$W^{(q)\prime}(a) \le W^{(q)\prime}(b) \qquad \text{for all } a^* \le a \le b,$$

then the barrier strategy at $a^*$ is optimal: $v_{a^*}(x) = v^*(x)$ for all $x$. The page assumes that $X$ has paths of unbounded variation or a finite Lévy measure, that $W^{(q)\prime}(0+)$ exists in $(0, \infty]$, and that $a^* < \infty$ attains the minimum of $W^{(q)\prime}$.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): strategies, $v_a$ and $v^*$.
- [Scale functions of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.
- [Sufficiently smooth functions for a spectrally negative Lévy process](sufficiently-smooth-functions.md): the smoothness hypothesis.
- [Optimal barrier level](optimal-barrier-level.md): $a^*$.

## Proof depends on

- [The HJB inequality above the optimal barrier suffices](hjb-inequality-above-the-optimal-barrier-suffices.md): it remains to show $(\Gamma - q)v_{a^*}(x) \le 0$ for $x > a^*$.
- [Generator equation for the barrier value below the barrier](generator-equation-for-the-barrier-value-below-the-barrier.md): $(\Gamma - q)v_x = 0$ on $(0, x)$ for every $x > a^*$.
- [Value of a barrier dividend strategy](value-of-a-barrier-dividend-strategy.md): for $x > a^*$ put $u = W^{(q)}/W^{(q)\prime}(x)$, which vanishes on $(-\infty, 0)$, and $\tilde h = v_{a^*} - u$. Then $v_x = u$ on $(-\infty, x]$, so $\Gamma v_x(y) = \Gamma u(y)$ for $y < x$, since $\Gamma$ at $y$ reads a function only on $(-\infty, y]$ and near $y$. The function $\tilde h$ is sufficiently smooth at $x$, Borel, right-continuous, continuous except possibly at $0$, and bounded on each $(-\infty, b]$, and at $x$: (i) $\tilde h''(x) = -W^{(q)\prime\prime}(x)/W^{(q)\prime}(x) \le 0$, as the hypothesis makes $W^{(q)\prime}$ nondecreasing on $[a^*, \infty)$; (ii) $\tilde h$ is nondecreasing on $[0, x]$, being continuous there with derivative $W^{(q)\prime}(u)\,(1/W^{(q)\prime}(a^*) - 1/W^{(q)\prime}(x)) \ge 0$ on $(0, a^*)$ and $1 - W^{(q)\prime}(u)/W^{(q)\prime}(x) \ge 0$ on $(a^*, x)$; (iii) $\tilde h(x) \ge \tilde h(0)$ $= W^{(q)}(0)\,(1/W^{(q)\prime}(a^*) - 1/W^{(q)\prime}(x)) \ge 0$ by (ii); (iv) $\tilde h'(x) = 1 - 1 = 0$. By (ii) and (iii), $\tilde h(x + z) \le \tilde h(x)$ for every $z < 0$ ($\tilde h = 0$ below $0$). So every term of $(\Gamma - q)\tilde h(x)$ is $\le 0$, and $(\Gamma - q)\tilde h(x) \le 0$.
- [Generator of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/generator-of-a-spectrally-negative-levy-process.md): $\Gamma$.
- [Continuity of the generator at points of smoothness](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/continuity-of-the-generator.md): with $\nu$ the Lévy measure of $X$, the set $A = \{x > 0 : \nu(\{-x\}) > 0\}$ is countable, since for each $n \ge 1$ the restriction of $\nu$ to $(-\infty, -1/n)$ is finite and so has at most $k\, \nu((-\infty, -1/n))$ atoms of mass at least $1/k$, for each $k \ge 1$. For $x > a^*$ with $x \notin A$, part 2 applies to $v_{a^*}$ (sufficiently smooth at $x$, as it is linear on $(a^*, \infty)$), since $v_{a^*}$ is continuous at $x + z$ unless $z = -x$, a $\nu$-null point. The same limit holds for $\tilde h$: $(\Gamma - q)\tilde h(y) \to (\Gamma - q)\tilde h(x)$ as $y \uparrow x$. Under bounded variation part 2 applies to $v_{a^*} - v_x$, which is then sufficiently smooth at $x$ and continuous except possibly at $0$, and $(\Gamma - q)(v_{a^*} - v_x)(y) = (\Gamma - q)\tilde h(y)$ for every $y \in (0, x]$, since the two functions agree on $(-\infty, x]$, both have derivative $0$ at $x$, and $\Gamma$ has no second-order term. Under unbounded variation the limit is the one that the source takes by dominated convergence in its proof of Theorem 2 (the display after (5)), written there for $v_{a^*} - v_x$ and with the limit of $v_x''$ from the left. With this limit and $(\Gamma - q)v_x = 0$ on $(0, x)$ one gets the display after this list. For any $x > a^*$, choose $x_n \downarrow x$ with $x_n \notin A$; part 1 gives $(\Gamma - q)v_{a^*}(x) = \lim_n (\Gamma - q)v_{a^*}(x_n) \le 0$.
- [Barrier strategies are admissible](barrier-strategies-are-admissible.md): $\pi_{a^*}$ is admissible.

For $x > a^*$ with $x \notin A$:

$$(\Gamma - q)v_{a^*}(x) = \lim_{y \uparrow x} (\Gamma - q)v_{a^*}(y) = \lim_{y \uparrow x} \bigl[(\Gamma - q)\tilde h(y) + (\Gamma - q)v_x(y)\bigr] = (\Gamma - q)\tilde h(x) \le 0.$$

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3 (definition of $a^*$), Theorem 2 with its proof, and Lemmas 4 and 5.
