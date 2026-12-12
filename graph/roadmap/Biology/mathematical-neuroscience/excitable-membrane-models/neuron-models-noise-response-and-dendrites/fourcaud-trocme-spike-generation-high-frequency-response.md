# Fourcaud-Trocme-Hansel-van Vreeswijk-Brunel high-frequency response law of spike generation

For noise-driven integrate-and-fire neurons, the high-frequency linear response of the firing rate is set by the spike-initiation current: it decays like $1/\omega$ for exponential spike initiation, like $1/\omega^2$ for quadratic initiation, and like $1/\sqrt{\omega}$ for a hard threshold.

Let $\tau \dot V = -V + \psi(V) + \mu(t) + \sigma\sqrt{2\tau}\,\xi(t)$ with white noise $\xi$ and $\tau, \sigma > 0$, where a spike occurs when $V$ reaches $+\infty$ (or the threshold $\theta$ for the leaky model) and $V$ is reset to $V_r$. The leaky model has $\psi = 0$ with a hard threshold, the exponential model has $\psi(V) = \Delta_T e^{(V - V_T)/\Delta_T}$ with $\Delta_T > 0$, and the quadratic model replaces $-V + \psi(V)$ by $V^2/\Delta$ with $\Delta > 0$. Let $\mu(t) = \mu_0 + \epsilon \cos(\omega t)$ and let $\nu(t) = \nu_0 + \epsilon |\hat\nu(\omega)| \cos(\omega t - \phi(\omega)) + o(\epsilon)$ be the stationary firing-rate response, with $\nu_0 > 0$.

**Theorem (Fourcaud-Trocme, Hansel, van Vreeswijk and Brunel, 2003).** Under the hypotheses above, the linear response $\hat\nu(\omega)$ of the Fokker-Planck equation has the high-frequency asymptotics

$$
|\hat\nu(\omega)| \sim \begin{cases} C_{\mathrm{LIF}}\, \omega^{-1/2} & \text{leaky, hard threshold}, \\ C_{\mathrm{EIF}}\, \omega^{-1} & \text{exponential}, \\ C_{\mathrm{QIF}}\, \omega^{-2} & \text{quadratic}, \end{cases} \qquad \omega \to \infty ,
$$

with positive constants depending on $\nu_0$, $\sigma$ and the spike-initiation parameters (for the exponential model $C_{\mathrm{EIF}} \propto \nu_0 / (\tau \Delta_T)$), so the cutoff frequency of population transmission is determined by the sharpness $\Delta_T$ of spike initiation.

## Depends on

None.

## Proof depends on

- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fokker-Planck equation of the noisy nonlinear integrate-and-fire neuron and its stationary density.
2. Linear response to sinusoidal modulation and boundary-layer analysis at large frequency.
3. High-frequency decay laws for hard-threshold, exponential and quadratic spike currents.

## Sources

- [N. Fourcaud-Trocme, D. Hansel, C. van Vreeswijk and N. Brunel, *How spike generation mechanisms determine the neuronal response to fluctuating inputs*, J. Neurosci. 23 (2003), 11628-11640](https://doi.org/10.1523/JNEUROSCI.23-37-11628.2003)
