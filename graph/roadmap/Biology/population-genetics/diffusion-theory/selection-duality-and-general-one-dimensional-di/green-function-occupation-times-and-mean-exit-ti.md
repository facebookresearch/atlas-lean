# Green function, occupation times and mean exit times of a one-dimensional diffusion

Under the hypotheses of [the scale function and exit probabilities](scale-function-and-exit-probabilities-for-one-di.md), let $m(dy) = 2\, dy / (a(y)\, s'(y))$ be the speed measure and

$$G(x, y) = \frac{\bigl(s(x \wedge y) - s(l)\bigr)\bigl(s(r) - s(x \vee y)\bigr)}{s(r) - s(l)}$$

the Green kernel, with $\tau$ the exit time from $(l, r)$. Then for every nonnegative measurable $g$,

$$\mathbb{E}_x \int_0^\tau g(X_s)\, ds = \int G(x, y)\, g(y)\, m(dy) \in [0, \infty].$$

If in addition the weighted integral $\int_l^r (s(y) - s(l))(s(r) - s(y))\, m(dy)$ is finite, then $\mathbb{E}_x \tau = \int G(x, y)\, m(dy) < \infty$ and the identity holds for bounded signed $g$. Finite total mass of $m$ is not required.

## Depends on

- [Scale function and exit probabilities for one-dimensional diffusions (process level)](scale-function-and-exit-probabilities-for-one-di.md)
- [Backward generator of a one-dimensional diffusion](diffusion-generator.md)
- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Stroock–Varadhan diffusion tests](../../../../Probability/stochastic-calculus/stochastic-differential-equations/feynman-kac-and-stroock-varadhan/stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Continuity and compact support give integrability](../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Differentiating an indefinite integral at a point of continuity](../../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/has-deriv-at-integral-iic-of-continuous.md)
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Approximation of nonnegative measurable functions by simple functions](../../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md)

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981), <https://shop.elsevier.com/books/a-second-course-in-stochastic-processes/karlin/978-0-08-057050-1> (Green function and speed measure).
