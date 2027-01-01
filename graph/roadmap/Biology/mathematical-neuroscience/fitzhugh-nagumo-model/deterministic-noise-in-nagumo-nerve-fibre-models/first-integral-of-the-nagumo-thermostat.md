# First integral of the Nagumo thermostat

This page concerns conserved quantities of a deterministic noise model for a chain of coupled Nagumo cells. Such quantities are useful as a control in numerical simulations. The page asks for a first integral of the dynamics when one redundant variable is added.

**Setting.** A nerve fibre is modelled by a finite chain of diffusively coupled Nagumo cells, $\dot u_i=l\,\Delta u_i+f(u_i)$, $i\in I$, with discrete Laplacian $\Delta u_i=u_{i+1}-2u_i+u_{i-1}$ (Neumann ends), coupling $l>0$ and bistable current $f(u)=-ku(u-\alpha)(u-1)$, $0<\alpha<1$, $k>0$. With $V'=-f$, $V(0)=0$, and the energy

$$\mathcal V[u]=\sum_i\Big[\tfrac12l\,(u_i-u_{i-1})^2+V(u_i)\Big],$$

the chain is the gradient flow $\dot u_i=-\partial_i\mathcal V[u]$, where $\partial_i=\partial/\partial u_i$ and $\partial_i^2=\partial^2/\partial u_i^2$. Noise of intensity $D>0$ is modelled deterministically as fluctuation of membrane characteristics, through a conductance-like multiplier $\lambda$ and local current fluctuations $\eta_i$:

$$\dot u_i=-\lambda\,\partial_i\mathcal V[u]+\eta_i,\qquad \dot\lambda=\frac1{Q_\lambda}\sum_i\Big[(\partial_i\mathcal V[u])^2-D\,\partial_i^2\mathcal V[u]\Big],\qquad \dot\eta_i=-\frac1{Q_\eta}\,\partial_i\mathcal V[u],$$

with parameters $Q_\lambda,Q_\eta>0$. Here $\zeta$ is one extra real variable that is added to the system. A first integral is a function of the state that stays constant along every solution.

**Lemma.** For this extended dynamics, adjoining $\dot\zeta=-\lambda\sum_i\partial_i^2\mathcal V$ makes $\mathcal V+\tfrac12Q_\lambda\lambda^2+\tfrac12Q_\eta\sum_i\eta_i^2-D\zeta$ a first integral.

## Sources

- A. A. Samoletov, B. N. Vasiev, "On the noise modelling in a nerve fiber", arXiv:1105.2396 (2011), Section 3, extended dynamics with feedback functions $g$, $h_i$, Lemma 3, <https://doi.org/10.48550/arXiv.1105.2396>.
