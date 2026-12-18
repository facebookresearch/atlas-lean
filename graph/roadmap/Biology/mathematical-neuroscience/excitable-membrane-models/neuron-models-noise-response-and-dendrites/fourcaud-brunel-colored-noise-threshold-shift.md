# Fourcaud-Brunel colored-noise threshold shift for leaky integrate-and-fire neurons

For a leaky integrate-and-fire neuron driven by noise filtered with a short synaptic time constant, the firing rate equals the white-noise rate with threshold and reset shifted by a universal amount proportional to $\sqrt{\tau_s/\tau_m}$, involving $\zeta(1/2)$.

Let $\tau_m \dot V = -V + \mu + I_s$, $\tau_s \dot I_s = -I_s + \sigma\sqrt{\tau_m}\,\xi(t)$ with white noise $\xi$, $\tau_m, \tau_s, \sigma > 0$, threshold $\theta$, reset $V_r < \theta$, and let $k = \sqrt{\tau_s / \tau_m}$. Let $\nu_{\mathrm{w}}(\theta, V_r)$ denote the Siegert firing rate of the white-noise model with the same $\mu, \sigma$.

**Theorem (Fourcaud and Brunel, 2002).** Under the hypotheses above, as $k \to 0$ the stationary firing rate of the filtered-noise model satisfies

$$
\nu(\theta, V_r) = \nu_{\mathrm{w}}\Big(\theta + \frac{\sigma\alpha k}{2},\, V_r + \frac{\sigma\alpha k}{2}\Big) + O(k^2), \qquad \alpha = \sqrt{2}\,|\zeta(1/2)| ,
$$

where $\zeta$ is the Riemann zeta function; the shift arises from a boundary layer of width $O(k)$ at the threshold, in which the two-dimensional Fokker-Planck equation reduces to a half-range (Milne-type) problem.

## Depends on

None.

## Proof depends on

- [Siegert formula](../../siegert-mean-first-passage-formula/integral-firing-time.md)
- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-dimensional Fokker-Planck equation for voltage and synaptic current.
2. Boundary-layer expansion in k near threshold and the half-range problem with constant sqrt(2)|zeta(1/2)|.
3. Effective threshold and reset shift and the corrected firing rate to first order.

## Sources

- [N. Fourcaud and N. Brunel, *Dynamics of the firing probability of noisy integrate-and-fire neurons*, Neural Comput. 14 (2002), 2057-2110](https://doi.org/10.1162/089976602320264015)
- [N. Brunel and S. Sergi, *Firing frequency of leaky integrate-and-fire neurons with synaptic current dynamics*, J. Theor. Biol. 195 (1998), 87-95](https://doi.org/10.1006/jtbi.1998.0782)
