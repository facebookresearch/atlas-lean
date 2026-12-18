# Brunel-Latham firing rate of the quadratic integrate-and-fire neuron with synaptic noise

For the quadratic integrate-and-fire neuron with synaptically filtered noise, the firing rate differs from the white-noise rate by a correction of order $\tau_s/\tau$ for short synaptic time constants, and tends to an adiabatic average of the deterministic rate for long ones at fixed input variance.

Let $\tau \dot V = V^2 + \mu + I(t)$ with spikes at $V = +\infty$ and reset to $-\infty$, $\tau > 0$, where $I$ is a stationary Ornstein-Uhlenbeck current with correlation time $\tau_s > 0$. In the short-correlation regime $I = \sigma\sqrt{2\tau}\,\eta$ with $\tau_s \dot\eta = -\eta + \xi$ and $\xi$ unit white noise, so that $I$ tends to white noise of fixed intensity as $\tau_s \to 0$; in the long-correlation regime the stationary variance of $I$ is held fixed at $s^2 > 0$. For constant input $J$ the deterministic rate is $\nu_{\mathrm{det}}(J) = \sqrt{J}/(\pi\tau)$ for $J > 0$ and $0$ for $J \le 0$; let $\nu_{\mathrm{w}}$ be the white-noise rate.

**Theorem (Brunel and Latham, 2003).** Under the hypotheses above, in the short-correlation regime $\nu(\tau_s) = \nu_{\mathrm{w}} + O(\tau_s/\tau)$ as $\tau_s/\tau \to 0$, and in the long-correlation regime

$$
\lim_{\tau_s/\tau \to \infty} \nu(\tau_s) = \int_{\mathbb{R}} \nu_{\mathrm{det}}(\mu + x)\, \frac{e^{-x^2/(2 s^2)}}{\sqrt{2\pi}\, s}\, dx .
$$

Unlike the leaky integrate-and-fire neuron, whose short-correlation correction is of order $\sqrt{\tau_s/\tau}$, the quadratic model has no square-root correction. The authors combine both expansions into an approximation over all $\tau_s$ that they test numerically, mainly in the suprathreshold regime.

## Depends on

- [Lindner-Longtin-Bulsara firing rate and CV of a white-noise-driven theta neuron](lindner-longtin-bulsara-noisy-theta-neuron-rate.md)

## Proof depends on

- [Lindner-Longtin-Bulsara firing rate and CV of a white-noise-driven theta neuron](lindner-longtin-bulsara-noisy-theta-neuron-rate.md)
- [The theta model of type I excitability](../ermentrout-kopell-canonical-theta-model-for-type-i-excitability.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fokker-Planck equation of the QIF neuron with an Ornstein-Uhlenbeck input current in both normalizations.
2. Short-correlation expansion and the order tau_s/tau of the correction.
3. Long-correlation adiabatic limit at fixed input variance; numerical matching of the two regimes.

## Sources

- [N. Brunel and P. E. Latham, *Firing rate of the noisy quadratic integrate-and-fire neuron*, Neural Comput. 15 (2003), 2281-2306](https://doi.org/10.1162/089976603322362365)
