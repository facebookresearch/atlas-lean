# Spike map with a = 0 is conjugate to a translation

This page is about the adaptive-threshold spiking model in the special case where the threshold does not follow the input and only decays between spikes. It asks how the map from one spike time to the next behaves as a dynamical system, and what this means for the reliability of spike timing.

Let $I(t)$ be a continuous input and let the threshold $\theta(t)$ obey, in units of its time constant,

$$\frac{d\theta}{dt} = a\,I(t) - \theta(t), \qquad a \ge 0,$$

where $a$ is a fixed parameter, with a spike at each time $s$ where $\theta(s) = I(s)$, after which the threshold is multiplied by $\rho > 1$ ($\theta \mapsto \rho\theta$). Define the spike map $\varphi(t)$ as the first time $s > t$ with $\theta(s) = I(s)$, given $\theta(t) = \rho I(t)$. The range of $\varphi$ is the set of all times $\varphi(t)$. Here $\log$ is the natural logarithm. A map $\varphi$ on a set $R$ is topologically conjugate to a map $T$ when there is a homeomorphism $\psi$ from $R$ onto its image with $\psi\circ\varphi = T\circ\psi$ on $R$. Write $T(t) = t + \log\rho$.

**Theorem.** For $a = 0$, two successive spikes satisfy $\rho\,I(t)\,e^{t - \varphi(t)} = I(\varphi(t))$, i.e. $\log\rho + \log I(t) + t = \log I(\varphi(t)) + \varphi(t)$; the restriction of $\varphi$ to its range is topologically conjugate to the translation $t \mapsto t + \log\rho$, so spike timing is neutrally stable and sensitive to initial conditions and noise.

## Expansion

For $a = 0$ the threshold decays as $\rho I(t)e^{-(s-t)}$ after a spike, which gives the identity; with $\psi(t) = \log I(t) + t$ it reads $\psi\circ\varphi = T\circ\psi$ for $T(t) = t + \log\rho$, and one checks that $\psi$ is a homeomorphism on the range of $\varphi$.

## Sources

- R. Brette, "Spiking models for level-invariant encoding", Frontiers in Computational Neuroscience 5 (2012) 63, <https://doi.org/10.3389/fncom.2011.00063>, PMCID PMC3254166. Appendix B, Theorem 1.
