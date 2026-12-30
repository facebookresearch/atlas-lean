# Hitting probabilities equal scale ratios when both endpoints are accessible

Let $X$ be a continuous $[0, 1]$-valued solution of the martingale problem for $L = b\, \frac{d}{dx} + \frac{a}{2} \frac{d^2}{dx^2}$, with $a > 0$ and $b$ continuous on $(0, 1)$, whose scale function $S$, with [scale density](scale-density.md) and $S(0) = 0$, is finite at both endpoints. Suppose both endpoints are accessible: with speed measure $m(dy) = 2\, dy/(a(y) S'(y))$ and some $c \in (0, 1)$, $\Sigma(0) = \int_0^c S(y)\, m(dy) < \infty$ and $\Sigma(1) = \int_c^1 (S(1) - S(y))\, m(dy) < \infty$. Then, with $\tau$ the hitting time of $\{0, 1\}$,

$$\mathbb{P}_x(X_\tau = 1) = \frac{S(x)}{S(1)}, \qquad x \in (0, 1).$$

## Depends on

- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Backward generator of a one-dimensional diffusion](diffusion-generator.md)
- [Scale density of a one-dimensional diffusion](scale-density.md)
- [Scale function of a one-dimensional diffusion](scale-function.md)
- [Speed measure of a one-dimensional diffusion](../scale-and-speed-of-one-dimensional-diffusions/speed-measure.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Hitting time of a closed set](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Dirichlet ratio of the scale function](fixation-prob.md)

## Proof depends on

- [Accessible endpoints give almost sure exit with finite mean exit time](finite-accessibility-integrals-at-both-endpoints.md)
- [Scale function and exit probabilities for one-dimensional diffusions (process level)](scale-function-and-exit-probabilities-for-one-di.md)

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981), Chapter 15 (hitting probabilities).
