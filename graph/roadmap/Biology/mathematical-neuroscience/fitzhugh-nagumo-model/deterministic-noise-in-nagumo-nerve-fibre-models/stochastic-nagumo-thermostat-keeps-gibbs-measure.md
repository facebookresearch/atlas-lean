# Stochastic Nagumo thermostat keeps Gibbs measure

This page concerns a deterministic noise model for a chain of coupled Nagumo cells. To help ergodicity, one Gaussian white noise is added to the equation of the membrane multiplier. The page asks which measure on the extended phase space this perturbed dynamics preserves.

**Setting.** A nerve fibre is modelled by a finite chain of diffusively coupled Nagumo cells, $\dot u_i=l\,\Delta u_i+f(u_i)$, $i\in I$, with discrete Laplacian $\Delta u_i=u_{i+1}-2u_i+u_{i-1}$ (Neumann ends), coupling $l>0$ and bistable current $f(u)=-ku(u-\alpha)(u-1)$, $0<\alpha<1$, $k>0$. With $V'=-f$, $V(0)=0$, and the energy

$$\mathcal V[u]=\sum_i\Big[\tfrac12l\,(u_i-u_{i-1})^2+V(u_i)\Big],$$

the chain is the gradient flow $\dot u_i=-\partial_i\mathcal V[u]$, where $\partial_i=\partial/\partial u_i$ and $\partial_i^2=\partial^2/\partial u_i^2$. Noise of intensity $D>0$ is modelled deterministically as fluctuation of membrane characteristics, through a conductance-like multiplier $\lambda$ and local current fluctuations $\eta_i$:

$$\dot u_i=-\lambda\,\partial_i\mathcal V[u]+\eta_i,\qquad \dot\lambda=\frac1{Q_\lambda}\sum_i\Big[(\partial_i\mathcal V[u])^2-D\,\partial_i^2\mathcal V[u]\Big],\qquad \dot\eta_i=-\frac1{Q_\eta}\,\partial_i\mathcal V[u],$$

with parameters $Q_\lambda,Q_\eta>0$. Let $\gamma>0$ be a parameter and let $\xi(t)$ be a standard Gaussian white noise, with $\langle\xi(t)\rangle=0$ and $\langle\xi(t)\xi(t')\rangle=\delta(t-t')$. The stochastically perturbed extended dynamics keeps the equations for $u_i$ and $\eta_i$ and replaces the equation for $\lambda$ by

$$\dot\lambda=\frac1{Q_\lambda}\sum_i\Big[(\partial_i\mathcal V[u])^2-D\,\partial_i^2\mathcal V[u]\Big]-\gamma\lambda+\sqrt{2\gamma D/Q_\lambda}\,\xi(t).$$

**Theorem.** For $Q_\lambda,Q_\eta>0$ the augmented measure

$$d\mu\ \propto\ \exp\Big\{-\frac1D\Big(\mathcal V[u]+\tfrac12Q_\lambda\lambda^2+\tfrac12Q_\eta\sum_i\eta_i^2\Big)\Big\}\prod_i du_i\,d\lambda\,d\eta_i$$

remains invariant when the extended dynamics is additionally perturbed stochastically in the way specified by the source, that is, it is invariant for the stochastically perturbed extended dynamics above, with the extra terms $-\gamma\lambda+\sqrt{2\gamma D/Q_\lambda}\,\xi(t)$ in the equation for $\lambda$.

## Sources

- A. A. Samoletov, B. N. Vasiev, "On the noise modelling in a nerve fiber", arXiv:1105.2396 (2011), Section 3, extended dynamics with feedback functions $g$, $h_i$, Theorem 4, <https://doi.org/10.48550/arXiv.1105.2396>.
