# Lorentzian red-noise power spectrum of the Hasselmann model

Integrating white-noise weather forcing through a linearly damped thermal reservoir converts a flat weather spectrum into a Lorentzian red-noise climate spectrum that is flat at low frequencies and decays as $\omega^{-2}$ at high frequencies.

Let $C, \lambda, \sigma > 0$, set $\gamma = \lambda/C > 0$, and let $(T_t)_{t \ge 0}$ be the stationary solution of the [Hasselmann stochastic climate model](hasselmann-stochastic-climate-model.md) $C\,dT_t = -\lambda\,T_t\,dt + \sigma\,dW_t$.

**Exponential autocovariance.** By the [stationary Ornstein–Uhlenbeck covariance](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-stationary-covariance.md) and [stationary law](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/has-law-eval-2.md), for all $t \ge 0$ and $\tau \ge -t$ the autocovariance depends only on $|\tau|$ and equals

$$
R(\tau) = \mathrm{Cov}(T_t, T_{t+\tau}) = \frac{\sigma^2}{2 C \lambda}\,e^{-\gamma |\tau|},
$$

with stationary variance $R(0) = \sigma^2/(2 C \lambda)$.

**Lorentzian power spectral density.** The two-sided Fourier transform of the autocovariance is the Lorentzian red-noise spectrum

$$
S(\omega) = \int_{-\infty}^{\infty} R(\tau)\,e^{-i\omega\tau}\,d\tau = \frac{\sigma^2 / C^2}{\gamma^2 + \omega^2} = \frac{\sigma^2}{\lambda^2 + C^2 \omega^2} \qquad (\omega \in \mathbb{R}).
$$

**Reddening and variance recovery.** The spectrum $S(\omega)$ is strictly decreasing in $|\omega|$, approaches the white plateau $\sigma^2/\lambda^2$ as $\omega \to 0$, decays as $(\sigma/C)^2 \omega^{-2}$ as $|\omega| \to \infty$, and recovers the total variance via the zero-lag inverse Fourier transform:

$$
\frac{1}{2\pi}\int_{-\infty}^{\infty} S(\omega)\,d\omega = \frac{\sigma^2}{2 C \lambda}.
$$

## Depends on

- [Hasselmann stochastic climate model](hasselmann-stochastic-climate-model.md)
- [Covariance of the stationary Ornstein–Uhlenbeck process](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-stationary-covariance.md)
- [Stationary law of the Ornstein–Uhlenbeck process](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/has-law-eval-2.md)

## Proof depends on

- [Hasselmann stochastic climate model](hasselmann-stochastic-climate-model.md)
- [Covariance of the stationary Ornstein–Uhlenbeck process](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-stationary-covariance.md)
- [Stationary law of the Ornstein–Uhlenbeck process](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/has-law-eval-2.md)
- [Integrals of Lorentzian and hyperbolic rates](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integral-rational-rates.md)

## Sources

- K. Hasselmann, *Stochastic climate models Part I. Theory*, Tellus 28(6) (1976), 473–485, Section 3, [DOI:10.3402/tellusa.v28i6.11316](https://doi.org/10.3402/tellusa.v28i6.11316).
- C. Frankignoul and K. Hasselmann, *Stochastic climate models, Part II Application to sea-surface temperature anomalies and thermocline variability*, Tellus 29(4) (1977), 289–305, Section 2, [DOI:10.3402/tellusa.v29i4.11362](https://doi.org/10.3402/tellusa.v29i4.11362).
- C. W. Gardiner, *Stochastic Methods: A Handbook for the Natural and Social Sciences*, 4th ed., Springer (2009), Section 4.4, [Springer](https://link.springer.com/book/9783540707127).
