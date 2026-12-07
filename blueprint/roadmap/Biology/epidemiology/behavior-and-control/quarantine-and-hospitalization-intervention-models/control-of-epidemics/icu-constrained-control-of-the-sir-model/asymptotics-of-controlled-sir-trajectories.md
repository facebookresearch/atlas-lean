# Asymptotics of controlled SIR trajectories

This page describes the long-time behaviour of the SIR epidemic when contacts are reduced by a bounded control. It asks whether the susceptible density converges, what happens to the infectious density, and where the final susceptible density lies with respect to the threshold set by the strongest control.

**Model.** Normalized susceptible and infectious densities $s,i$ evolve under a contact-reducing control $u(t)\in[0,u_{\max}]$, $0\le u_{\max}<\beta$:

$$\dot s=-(\beta-u)\,s\,i,\qquad \dot i=(\beta-u)\,s\,i-\gamma i,\qquad s(0)=s_0,\ i(0)=i_0,$$

with $\beta,\gamma>0$, on the triangle $\mathbb T=\{(s,i)\in(0,1]^2:\ s+i\le1\}$, which is invariant. Here $\beta$ is the infection rate, $\gamma$ the recovery rate, $u_{\max}$ the largest control effort and $(s_0,i_0)\in\mathbb T$ the initial state. A measurable control is a measurable function $u:[0,\infty)\to[0,u_{\max}]$.

**Proposition.** For every measurable control, $s$ is strictly decreasing, $i(t)\to0$, and $s_\infty=\lim_{t\to\infty}s(t)\in(0,1)$ satisfies $s_\infty<\gamma/(\beta-u_{\max})$.

## Depends on

- [Solutions of the Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

- [Solutions of the Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Proposition 2.4. <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis, 31(4), 2024.
