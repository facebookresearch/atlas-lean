# Scale function and exit probabilities for one-dimensional diffusions (process level)

Let $X$ be a continuous $[l, r]$-valued solution of the martingale problem for $L = b\, \frac{d}{dx} + \frac{1}{2} a\, \frac{d^2}{dx^2}$, with $a$ and $b$ continuous on $(l, r)$ and $a > 0$ there, so that $s$ below is $C^2$ on $(l, r)$ with $Ls = 0$, and let

$$s(x) = \int_c^x \exp\Bigl(-\int_c^y \frac{2 b}{a}\Bigr)\, dy$$

be its increasing scale function, for some $c \in (l, r)$. Suppose that $s(l)$ and $s(r)$ are finite, and that the exit time $\tau = \inf\{t : X_t \in \{l, r\}\}$ satisfies $\mathbb{P}_x(\tau < \infty) = 1$: an endpoint is actually hit, not only approached. Then

$$\mathbb{P}_x(X_\tau = r) = \frac{s(x) - s(l)}{s(r) - s(l)}, \qquad x \in (l, r).$$

The hitting hypothesis holds, for instance, when both endpoints are accessible in the sense of the Feller boundary classification.

## Depends on

- [Backward generator of a one-dimensional diffusion](diffusion-generator.md)
- [Scale density of a one-dimensional diffusion](scale-density.md)
- [Scale function of a one-dimensional diffusion](scale-function.md)
- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Accessible endpoints give almost sure exit with finite mean exit time](finite-accessibility-integrals-at-both-endpoints.md)

## Proof depends on

- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Strong solutions solve the martingale problem](../../../../Probability/markov-chains/martingale-problems/strong-solutions-solve-the-martingale-problem.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Integrals of conditional expectations over conditioning events](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981), <https://shop.elsevier.com/books/a-second-course-in-stochastic-processes/karlin/978-0-08-057050-1> (scale function).
