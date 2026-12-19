# Junge lifetime–variability relation for atmospheric trace gases

In a linearly damped box model $dC/dt = E(t) - C/\tau$ with mean source $\bar{E} > 0$ and white-noise source fluctuations of amplitude $\sigma_E$, the stationary concentration is normal with mean $\bar{E}\tau$ and relative standard deviation $\sigma_E/(\bar{E}\sqrt{2\tau})$, which for $\sigma_E > 0$ falls as $\tau^{-1/2}$; Junge's empirical fit is closer to $\tau^{-1}$.

**Setting.** Let $C(t)$ be the concentration of a trace gas in a well-mixed box with a single first-order sink of lifetime $\tau > 0$ and a fluctuating source with mean $\bar{E} > 0$:

$$
\frac{dC}{dt} = E(t) - \frac{C}{\tau}.
$$

For white-noise fluctuations, let $W$ be a standard Brownian motion and $\sigma_E \ge 0$, and write $C = \bar{E}\tau + X$, where $X$ solves the Langevin equation $dX_t = -X_t\,dt/\tau + \sigma_E\,dW_t$ started from $X_0 \sim N(0, \sigma_E^2\tau/2)$ independent of $W$. The relative standard deviation is $\mathrm{RSD} = \sigma_C/\bar{C}$, with $\bar{C}$ and $\sigma_C$ the mean and standard deviation of $C_t$.

**Theorem.** For every $t \ge 0$, $C_t$ is normal with mean $\bar{E}\tau$ and variance $\sigma_E^2\tau/2$, so

$$
\mathrm{RSD} = \frac{\sigma_E}{\bar{E}\sqrt{2\tau}},
$$

which is strictly decreasing in $\tau$ when $\sigma_E > 0$.

*Proof.* The centered process $X$ is the pathwise Langevin solution with rate $\theta = 1/\tau > 0$ and noise amplitude $\sigma = \sigma_E$ started from the stationary law $N(0, \sigma^2/(2\theta))$, which is a stationary Ornstein–Uhlenbeck process; its value at every time has law $N(0, \sigma^2/(2\theta)) = N(0, \sigma_E^2\tau/2)$. Adding the constant $\bar{E}\tau$ shifts the mean, and dividing the standard deviation $\sigma_E\sqrt{\tau/2}$ by $\bar{E}\tau$ gives the RSD.

For $\sigma_E > 0$ the normal law gives negative concentrations positive probability, so the model is a sound approximation only when $\mathrm{RSD} \ll 1$; for $\sigma_E = 0$ the concentration is exactly the positive mean. White noise has power at arbitrarily low frequencies, which a long lifetime integrates up, hence the $\tau^{-1/2}$ law. Junge's empirical finding is that, for tropospheric gases with comparably distributed sources and sinks, relative variability falls roughly as the inverse of residence time.

**Worked example (not part of the theorem).** For a deterministic sinusoidal source fluctuation $a\sin(\omega t)$ with $a \ge 0$ and $\omega > 0$, direct substitution shows that $\bar{E}\tau + A\sin(\omega t - \varphi)$, with $A = a\tau/\sqrt{1 + \omega^2\tau^2}$ and $\varphi = \arctan(\omega\tau) \in (0, \pi/2)$, solves the equation, and the difference of two solutions decays as $e^{-t/\tau}$. Its root-mean-square deviation over a period is $A/\sqrt{2}$, so its RSD $a/(\sqrt{2}\,\bar{E}\sqrt{1 + \omega^2\tau^2})$ behaves like $\tau^{-1}$ when $\omega\tau \gg 1$, at fixed $a/\bar{E}$ and $\omega$. This illustrates how a law closer to Junge's $\tau^{-1}$ can arise from fluctuations faster than the lifetime; it is not an explanation of his spatial and temporal fit. The Hasselmann red-noise spectrum of stochastic climate models is the same Langevin equation applied to temperature.

## Depends on

- [Steady-state atmospheric lifetime and harmonic sum of parallel sinks](steady-state-atmospheric-lifetime-and-parallel-sinks.md)
- [Stationary Ornstein–Uhlenbeck process](../../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck.md)

## Proof depends on

- [Stationary start of the pathwise Langevin solution](../../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck-ou-path.md)
- [Stationary law of the Ornstein–Uhlenbeck process](../../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/has-law-eval-2.md)

## Sources

- C. E. Junge, Residence time and variability of tropospheric trace gases, Tellus 26 (1974), 477–488, [DOI:10.3402/tellusa.v26i4.9853](https://doi.org/10.3402/tellusa.v26i4.9853)
- C. W. Gardiner, Stochastic Methods: A Handbook for the Natural and Social Sciences, 4th ed., Springer (2009), Section 4.4
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 2.1
