# Vanishing time average in the Nagumo thermostat

This page concerns time averages along solutions of a deterministic noise model for a chain of coupled Nagumo cells. It asks what the feedback equation of the membrane multiplier implies for the time average of the multiplier times the summed curvature of the energy.

**Setting.** A nerve fibre is modelled by a finite chain of diffusively coupled Nagumo cells, $\dot u_i=l\,\Delta u_i+f(u_i)$, $i\in I$, with discrete Laplacian $\Delta u_i=u_{i+1}-2u_i+u_{i-1}$ (Neumann ends), coupling $l>0$ and bistable current $f(u)=-ku(u-\alpha)(u-1)$, $0<\alpha<1$, $k>0$. With $V'=-f$, $V(0)=0$, and the energy

$$\mathcal V[u]=\sum_i\Big[\tfrac12l\,(u_i-u_{i-1})^2+V(u_i)\Big],$$

the chain is the gradient flow $\dot u_i=-\partial_i\mathcal V[u]$, where $\partial_i=\partial/\partial u_i$ and $\partial_i^2=\partial^2/\partial u_i^2$. Noise of intensity $D>0$ is modelled deterministically as fluctuation of membrane characteristics, through a conductance-like multiplier $\lambda$ and local current fluctuations $\eta_i$:

$$\dot u_i=-\lambda\,\partial_i\mathcal V[u]+\eta_i,\qquad \dot\lambda=\frac1{Q_\lambda}\sum_i\Big[(\partial_i\mathcal V[u])^2-D\,\partial_i^2\mathcal V[u]\Big],\qquad \dot\eta_i=-\frac1{Q_\eta}\,\partial_i\mathcal V[u],$$

with parameters $Q_\lambda,Q_\eta>0$. The time average of a quantity $A$ along a solution is $\overline{A}=\lim_{T\to\infty}\frac1T\int_0^TA(t)\,dt$.

**Lemma.** Along a solution of this extended dynamics, if $\lambda$ stays bounded and the time average of $\sum_i\eta_i\partial_i\mathcal V$ vanishes, then the time average of $\lambda\sum_i\partial_i^2\mathcal V$ vanishes.

## Sources

- A. A. Samoletov, B. N. Vasiev, "On the noise modelling in a nerve fiber", arXiv:1105.2396 (2011), Section 3, extended dynamics with feedback functions $g$, $h_i$, Lemma 1, <https://doi.org/10.48550/arXiv.1105.2396>.
