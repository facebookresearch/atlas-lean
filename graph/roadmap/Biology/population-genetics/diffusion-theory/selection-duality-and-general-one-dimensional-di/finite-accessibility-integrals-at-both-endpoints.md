# Accessible endpoints give almost sure exit with finite mean exit time

Let $X$ be a continuous $[l, r]$-valued solution of the [martingale problem](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md) for $L = b\, \frac{d}{dx} + \frac{a}{2} \frac{d^2}{dx^2}$ with domain $C_c^2((l, r))$, where $a$ and $b$ are continuous on $(l, r)$ and $a > 0$ there. For some $c \in (l, r)$, let $s(x) = \int_c^x \exp\bigl(-\int_c^y \frac{2b}{a}\bigr)\, dy$ be the scale function and $m(dy) = 2\, dy/(a(y)\, s'(y))$ the speed measure. Suppose both endpoints are accessible: $\Sigma(l) = \int_l^c (s(y) - s(l))\, m(dy) < \infty$ and $\Sigma(r) = \int_c^r (s(r) - s(y))\, m(dy) < \infty$ (Feller's accessibility integrals, which presuppose $s(l)$ and $s(r)$ finite). Then:

1. the weighted integral $\int_l^r (s(y) - s(l))(s(r) - s(y))\, m(dy)$ is finite;
2. $v(x) = \int G(x, y)\, m(dy)$, with $G(x, y) = \frac{(s(x \wedge y) - s(l))(s(r) - s(x \vee y))}{s(r) - s(l)}$, [the Dirichlet Green's function](green-function.md) as a density with respect to $m$ instead of $dy$, is bounded, of class $C^2$ on $(l, r)$, and satisfies $L v = -1$;
3. for the exit times $\tau_n = \inf\{t : X_t \notin (l_n, r_n)\}$ of intervals $[l_n, r_n] \uparrow (l, r)$, which are [stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md), $\mathbb{E}_x[t \wedge \tau_n] \le \sup v$ for all $x \in (l, r)$ and $t \ge 0$.

Hence $\lim_n \tau_n$ is finite almost surely and, by continuity of the paths, equals the hitting time $\tau$ of $\{l, r\}$: $\mathbb{P}_x(\tau < \infty) = 1$ and $\mathbb{E}_x \tau \le \sup v$.

## Depends on

- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Backward generator of a one-dimensional diffusion](diffusion-generator.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times (continuous time)](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Dirichlet Green's function of a one-dimensional diffusion](green-function.md)

## Proof depends on

- [Green's representation for a regular diffusion](diffusion-generator-integral-green-funct.md)
- [Change of variables in the Lebesgue integral on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981), Chapter 15 (accessibility and mean exit times).
