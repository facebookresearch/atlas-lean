# The HJB inequality above the optimal barrier suffices

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) with $q > 0$, suppose $X$ has paths of unbounded variation or a finite Lévy measure, suppose the $q$-scale function $W^{(q)}$ is [sufficiently smooth](sufficiently-smooth-functions.md), that $W^{(q)\prime}(0) = \lim_{x \downarrow 0} W^{(q)\prime}(x)$ exists in $(0, \infty]$, and let $a^*$ be the [optimal barrier level](optimal-barrier-level.md). Suppose $a^* < \infty$ and $W^{(q)\prime}(a^*) \le W^{(q)\prime}(x)$ for all $x \ge 0$. If

$$(\Gamma - q)v_{a^*}(x) \le 0 \qquad \text{for all } x > a^*,$$

with $\Gamma$ the [generator](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/generator-of-a-spectrally-negative-levy-process.md) of $X$, then $v_{a^*}(x) = v^*(x)$ for all $x \in \mathbb R$. The page assumes that $X$ has paths of unbounded variation or a finite Lévy measure, that $W^{(q)\prime}(0+)$ exists in $(0, \infty]$, and that $a^* < \infty$ attains the minimum of $W^{(q)\prime}$.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): $v_{a^*}$ and $v^*$.
- [Optimal barrier level](optimal-barrier-level.md): $a^*$.
- [Generator of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/generator-of-a-spectrally-negative-levy-process.md): $\Gamma$.
- [Sufficiently smooth functions for a spectrally negative Lévy process](sufficiently-smooth-functions.md): the hypothesis.

## Proof depends on

- [Verification lemma for de Finetti's dividend problem](verification-lemma-for-de-finetti-s-problem.md): applied to $\pi = \pi_{a^*}$. Its value $v_{a^*}$ is right-continuous at $0$, as $W^{(q)}$ is. Under bounded variation, when $\nu$ is finite by the hypothesis, $v_{a^*}' = 1$ on $(0, \infty)$ if $a^* = 0$, and otherwise $v_{a^*}'(0+) = W^{(q)\prime}(0)/W^{(q)\prime}(a^*)$, which is finite.
- [Initial value of the derivative of the scale function](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/initial-value-of-the-derivative-of-the-scale-function.md): with $\sigma = 0$ and $\nu$ finite, the right derivative of $W^{(q)}$ at $0$ is finite; by the mean value theorem it equals the limit $W^{(q)\prime}(0)$ assumed to exist.
- [Barrier strategies are admissible](barrier-strategies-are-admissible.md): $\pi_{a^*}$ is admissible, as the verification lemma requires.
- [Value of a barrier dividend strategy](value-of-a-barrier-dividend-strategy.md): $v_{a^*}' = W^{(q)\prime}/W^{(q)\prime}(a^*) \ge 1$ on $(0, a^*)$ by minimality, and $v_{a^*}' = 1$ on $(a^*, \infty)$; $v_{a^*}$ is sufficiently smooth on $(0, \infty) \setminus \{a^*\}$, and, when $X$ has bounded variation, also at $a^*$ (both one-sided derivatives equal $1$). If $a^* = 0$, $v_0(x) = x + W^{(q)}(0)/W^{(q)\prime}(0)$ for $x > 0$ and the hypothesis is the whole HJB inequality.
- [The barrier value solves the generator equation below the barrier](barrier-value-solves-the-generator-equation-below-the-barrier.md): $(\Gamma - q)v_{a^*} = 0$ on $(0, a^*)$ when $a^* > 0$; with the hypothesis, the HJB inequality holds on $(0, \infty) \setminus \{a^*\}$.
- [Fermat's theorem at a local minimum](../../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md): when $X$ has unbounded variation and $a^* > 0$, $a^*$ is an interior minimizer of $W^{(q)\prime}$, hence a local minimum, so $W^{(q)\prime\prime}(a^*) = 0$ ($W^{(q)}$ is twice continuously differentiable there); then $v_{a^*}''$ is continuous at $a^*$, both one-sided values being $0$, and $v_{a^*}$ is sufficiently smooth at $a^*$.
- [Continuity of the generator at points of smoothness](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/continuity-of-the-generator.md): part 1 at $x = a^* > 0$. The function $v_{a^*}$ vanishes on $(-\infty, 0)$, is continuous on $\mathbb R \setminus \{0\}$ and right-continuous at $0$ (as $W^{(q)}$ is), hence Borel, is bounded on each $(-\infty, b]$, and is sufficiently smooth at $a^*$ by the previous item (or directly, under bounded variation). So $(\Gamma - q)v_{a^*}(a^*)$ $= \lim_{y \downarrow a^*} (\Gamma - q)v_{a^*}(y) \le 0$ by the hypothesis, and the HJB inequality holds on all of $(0, \infty)$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 5, Lemma 5 and its proof.
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 5, Theorem 2(ii) (the corresponding statement for the barrier level $c^*$ of that paper).
