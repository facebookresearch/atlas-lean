# Level invariance of the adaptive-threshold model

This page is about a spiking model in which the input is compared with a dynamic threshold, and the threshold is reset by multiplication at each spike. It asks how the spike times change when the input is scaled by a positive factor.

Let $I(t)$ be a continuous input and let the threshold $\theta(t)$ obey, in units of its time constant,

$$\frac{d\theta}{dt} = a\,I(t) - \theta(t), \qquad a \ge 0,$$

where $a$ is a fixed parameter, with a spike at each time $s$ where $\theta(s) = I(s)$, after which the threshold is multiplied by $\rho > 1$ ($\theta \mapsto \rho\theta$). Define the spike map $\varphi(t)$ as the first time $s > t$ with $\theta(s) = I(s)$, given $\theta(t) = \rho I(t)$. Let $\lambda$ be a positive number by which the input is scaled.

**Theorem.** The dynamics are homogeneous of degree one in $(I, \theta)$, so replacing $I$ by $\lambda I$ for any $\lambda > 0$ leaves the spike map, and hence the spike times, unchanged.

## Remarks

The source's claims beyond the statement above. If $a \ge 1$, the responses to constant currents are phasic, which seems to be the case for bushy cells of the cochlear nucleus: fast ramp currents evoke spikes but slow ramps do not (Appendix A.1).

## Sources

- R. Brette, "Spiking models for level-invariant encoding", Frontiers in Computational Neuroscience 5 (2012) 63, <https://doi.org/10.3389/fncom.2011.00063>, PMCID PMC3254166. Section 2.1, “A simple model” (the model and its level invariance, Figure 4A); Appendix A.1 (phasic responses).
