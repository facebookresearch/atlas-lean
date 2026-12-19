# Integral action of the antithetic controller

Augment an [open-loop reaction network](../network-control-and-stability/antithetic-integral-feedback/open-loop.md) with species $X_1, \dots, X_d$, actuated species $X_1$ and regulated species $X_\ell$, by the antithetic controller of Briat, Gupta and Khammash (2016): the [closed loop](../network-control-and-stability/antithetic-integral-feedback/closed-loop-rate.md) adds the reference reaction $\emptyset \to Z_1$ at rate $\mu$, the measurement reaction $\emptyset \to Z_2$ at rate $\theta X_\ell$, the comparison reaction $Z_1 + Z_2 \to \emptyset$ at rate $\eta Z_1 Z_2$ and the actuation reaction $\emptyset \to X_1$ at rate $k Z_1$, with $\mu, \theta, \eta, k > 0$. Let $(X(t), Z_1(t), Z_2(t))$ be a nonexplosive closed-loop Markov jump process. Assume $Z_1(0)$ and $Z_2(0)$ are integrable and that $t\mapsto \mathbb E[X_\ell(t)]$ and $t\mapsto \mathbb E[Z_1(t)Z_2(t)]$ are locally integrable. Then the controller means are locally absolutely continuous and their derivatives satisfy, for almost every $t$,

$$\frac{d\,\mathbb{E}[Z_1(t)]}{dt} = \mu - \eta\,\mathbb{E}[Z_1(t)Z_2(t)], \qquad \frac{d\,\mathbb{E}[Z_2(t)]}{dt} = \theta\,\mathbb{E}[X_\ell(t)] - \eta\,\mathbb{E}[Z_1(t)Z_2(t)],$$

so the difference $\delta_Z(t) = Z_1(t) - Z_2(t)$ satisfies

$$\frac{d\,\mathbb{E}[\delta_Z(t)]}{dt} = \mu - \theta\,\mathbb{E}[X_\ell(t)],$$

and, with the set-point tracking error $e(t) = \mu/\theta - \mathbb{E}[X_\ell(t)]$,

$$\mathbb{E}[\delta_Z(t)] = \theta\int_0^t e(s)\,ds + \mathbb{E}[\delta_Z(0)].$$

## Proof sketch

On any finite time interval, the expected count of each reaction that changes $Z_1$ or $Z_2$ equals the integral of its expected intensity. This follows by stopping the corresponding compensated count on bounded intensity integrals and passing to the limit using integrability. The two means equal their initial values plus the expected birth counts minus the same expected comparison count. This gives the first two derivative equations almost everywhere and cancels the common term in their difference. The integrated equation holds for every time. No ergodicity assumption is needed for that identity.

## Remarks

The first-moment equations are not closed: the mixed second moment is not determined by the two first moments. The mean actuation depends in part on the integrated error, since $\mathbb{E}[Z_1]=\mathbb{E}[\delta_Z]+\mathbb{E}[Z_2]$; it is not a function of the error integral alone.

[Set-point tracking under ergodicity](../network-control-and-stability/antithetic-integral-feedback/tendsto-expectation-of-is-ergodic.md) additionally uses bounded moments (Theorem 1). Convergence in law and a uniform second-moment bound give convergence of the first moments by uniform integrability. Divide the integrated identity by time and use the time average of the convergent mean: the left-hand side after subtracting its initial value is bounded divided by time, so the limiting error is zero. This argument does not infer convergence of the derivative merely from convergence of the mean.

The separate [unimolecular result](../network-control-and-stability/antithetic-integral-feedback/is-ergodic-and-tendsto-of-unimolecular.md) states Theorem 2 with the stability, controllability and accessibility conditions and links the description of the closed-loop limits through the stationary balance. See the [deterministic counterpart](has-perfect-adaptation-of-has-integral-f.md) for background, not as a proof of stochastic tracking.

## Depends on

- [Open Loop](../network-control-and-stability/antithetic-integral-feedback/open-loop.md)
- [Closed Loop Rate](../network-control-and-stability/antithetic-integral-feedback/closed-loop-rate.md)
- [Jump–hold realization](../network-control-and-stability/antithetic-integral-feedback/is-jump-hold.md)

## Proof depends on

See Expansion for the count identity.

## Expansion

Link a standalone expected-count/compensator identity for nonexplosive countable-state jump processes with integrable intensities on bounded time intervals. The common comparison count then cancels in the difference equation.

## Sources

- C. Briat, A. Gupta and M. Khammash, Antithetic integral feedback ensures robust perfect adaptation in noisy biomolecular networks, *Cell Systems* 2 (2016), 15–26, <https://doi.org/10.1016/j.cels.2016.01.004>, Eqs. (2)–(4), Theorems 1–2, and Supplemental Information §§S4.3 and S6. The local integrability hypotheses and the almost-everywhere derivative convention make the moment calculation precise.
