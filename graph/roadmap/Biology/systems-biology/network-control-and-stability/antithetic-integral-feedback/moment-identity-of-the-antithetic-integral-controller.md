# Moment identity of the antithetic integral controller

Consider the closed loop of an [open-loop network](open-loop.md) and the antithetic integral controller with the [jump rates](closed-loop-rate.md) for parameters $\mu, \theta, \eta, k > 0$ and the regulated species $X_\ell$, and a
[jump–hold realization](is-jump-hold.md) $(X(t), Z_1(t), Z_2(t))_{t \ge 0}$ of it that does not explode almost surely, with an arbitrary initial law such that $\mathbb E[Z_1(0)]$ and $\mathbb E[Z_2(0)]$ are finite. Then:

1. for every $t \ge 0$, $\mathbb E[Z_1(t)] \le \mathbb E[Z_1(0)] + \mu t$, and in $[-\infty, \infty)$

    $$
    \mathbb E[Z_1(t) - Z_2(t)] = \mathbb E[Z_1(0) - Z_2(0)] + \mu t - \theta \int_0^t \mathbb E[X_\ell(s)]\, ds ;
    $$

2. if $\mathbb E[X_\ell(s)]$ is finite and continuous in $s \in [0, \infty)$, then $\mathbb E[Z_1(t) - Z_2(t)]$ is differentiable in $t$ with the derivative $\mu - \theta\, \mathbb E[X_\ell(t)]$;
3. if $\mathbb E[Z_1(t) - Z_2(t)]/t \to 0$ as $t \to \infty$, for example if the first moments of $Z_1$ and $Z_2$ are bounded, then

    $$
    \frac1t \int_0^t \mathbb E[X_\ell(s)]\, ds \to \frac\mu\theta \qquad (t \to \infty) .
    $$

If $\int_0^t \mathbb E[X_\ell(s)]\, ds = \infty$, both sides in the first item are $-\infty$. The third item needs no ergodicity; if the closed loop is ergodic, the mean itself converges, by [Set-point tracking under ergodicity](tendsto-expectation-of-is-ergodic.md).

## Depends on

- [Open Loop](open-loop.md)
- [Closed Loop Rate](closed-loop-rate.md)
- [Is Jump Hold](is-jump-hold.md)
- [State At](state-at.md)

## Proof depends on

- [Jump Prob](jump-prob.md)
- [Jump Time](jump-time.md)
- [Hold Rate](hold-rate.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

A good expansion states separately the formula for the expected number of jumps of a given kind up to a time as the expected integral of their rate.

## Related topics

- [Set-point tracking under ergodicity](tendsto-expectation-of-is-ergodic.md)
- [Integral feedback implies perfect adaptation](../../integral-feedback-and-perfect-adaptation/has-perfect-adaptation-of-has-integral-f.md): the deterministic counterpart

## Sources

- C. Briat, A. Gupta and M. Khammash, "Antithetic integral feedback ensures robust perfect adaptation in noisy biomolecular networks", *Cell Systems* 2 (2016), 15–26, Eqs. (3) and (4), <https://arxiv.org/abs/1410.6064>,
  for the identity (not read; unverified). The form given here and its proof are derived here.
