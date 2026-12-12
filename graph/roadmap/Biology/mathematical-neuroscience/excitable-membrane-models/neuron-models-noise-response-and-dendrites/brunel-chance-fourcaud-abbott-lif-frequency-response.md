# Brunel-Chance-Fourcaud-Abbott high-frequency response of the leaky integrate-and-fire neuron

A leaky integrate-and-fire neuron driven by white noise transmits fast modulations of its mean input with a gain decaying like $1/\sqrt{\omega}$; with synaptically filtered noise the high-frequency gain stays finite, and modulation of a positive noise variance is transmitted at all frequencies.

Let $\tau \dot V = -V + \mu(t) + \sigma(t)\sqrt{\tau}\,\eta(t)$ with threshold $\theta$, reset $V_r < \theta$ and $\tau > 0$, where either $\eta$ is Gaussian white noise with $\langle \eta(t)\eta(t') \rangle = \delta(t - t')$, or $\eta$ is the Ornstein-Uhlenbeck process $\tau_s \dot\eta = -\eta + \xi$ driven by such white noise $\xi$, with fixed correlation time $\tau_s > 0$. The baseline noise amplitude is $\sigma_0 > 0$, the baseline mean is $\mu_0$, and the stationary rate is $\nu_0 > 0$. Consider the modulations $\mu = \mu_0 + \epsilon\cos\omega t$ with $\sigma \equiv \sigma_0$, or $\sigma^2 = \sigma_0^2 (1 + \epsilon\cos\omega t)$ with $\mu \equiv \mu_0$ and $0 < \epsilon < 1$, and the linear rate response $\hat\nu(\omega)$, the coefficient of $\epsilon$ in the rate.

**Theorem (Brunel, Chance, Fourcaud and Abbott, 2001).** Under the hypotheses above, for white noise and mean modulation $|\hat\nu(\omega)| \sim c_1 \omega^{-1/2}$ as $\omega \to \infty$, with phase lag tending to $\pi/4$; for white noise with variance modulation, and for filtered noise at fixed $\tau_s > 0$ with mean modulation, the response has a finite positive high-frequency limit,

$$
0 < \lim_{\omega \to \infty} |\hat\nu(\omega)| < \infty ,
$$

and in the subsequent limit $\tau_s / \tau \to 0$ the filtered-noise limit grows like $\sqrt{\tau / \tau_s}$ to leading order. The constants $c_1$ and the limits depend explicitly on $\mu_0$, $\sigma_0$, $\theta$ and $V_r$.

## Depends on

- [Fourcaud-Brunel colored-noise threshold shift for leaky integrate-and-fire neurons](fourcaud-brunel-colored-noise-threshold-shift.md)

## Proof depends on

- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)
- [Ricciardi transfer function and self-consistent population rates](../../fokker-planck-population-density-of-integrate-and-fire-neurons/ricciardi-transfer-function-and-self-consistent-population-rates.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stationary Fokker-Planck solution with absorbing threshold, reinjection at reset and the Ricciardi rate.
2. Linear response to mean and variance modulation via confluent hypergeometric functions, and for filtered noise via the two-dimensional Fokker-Planck equation at fixed tau_s.
3. High-frequency asymptotics, followed by the small-correlation-time limit of the filtered-noise result.

## Sources

- [N. Brunel, F. S. Chance, N. Fourcaud and L. F. Abbott, *Effects of synaptic noise and filtering on the frequency response of spiking neurons*, Phys. Rev. Lett. 86 (2001), 2186-2189](https://doi.org/10.1103/PhysRevLett.86.2186)
