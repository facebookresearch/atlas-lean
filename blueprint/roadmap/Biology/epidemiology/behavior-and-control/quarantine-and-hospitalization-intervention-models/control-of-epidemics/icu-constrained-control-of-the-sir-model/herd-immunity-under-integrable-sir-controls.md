# Herd immunity under integrable SIR controls

This page asks whether a contact-reducing control with a finite total effort over the infinite horizon still lets the controlled SIR epidemic reach herd immunity. In other words, it asks whether the final susceptible density then falls below the herd-immunity threshold.

**Model.** Normalized susceptible and infectious densities $s,i$ evolve under a contact-reducing control $u(t)\in[0,u_{\max}]$, $0\le u_{\max}<\beta$:

$$\dot s=-(\beta-u)\,s\,i,\qquad \dot i=(\beta-u)\,s\,i-\gamma i,\qquad s(0)=s_0,\ i(0)=i_0,$$

with $\beta,\gamma>0$, on the triangle $\mathbb T=\{(s,i)\in(0,1]^2:\ s+i\le1\}$, which is invariant. Here $\beta$ is the infection rate, $\gamma$ the recovery rate, $u_{\max}$ the largest control effort and $(s_0,i_0)\in\mathbb T$ the initial state. A measurable control is a measurable function $u:[0,\infty)\to[0,u_{\max}]$.

The final susceptible density is $s_\infty=\lim_{t\to\infty}s(t)$. This limit exists because $s$ is strictly decreasing and positive ([Asymptotics of controlled SIR trajectories](asymptotics-of-controlled-sir-trajectories.md)). The number $\gamma/\beta$ is the herd-immunity threshold. $L^1(0,\infty)$ is the set of controls with $\int_0^\infty u(t)\,dt<\infty$.

**Theorem.** Let $u$ be a measurable control. If moreover $u\in L^1(0,\infty)$, then $s_\infty<\gamma/\beta$ (the herd-immunity threshold is crossed).

## Depends on

- [Solutions of the Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Asymptotics of controlled SIR trajectories](asymptotics-of-controlled-sir-trajectories.md)

## Proof depends on

- [Solutions of the Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Asymptotics of controlled SIR trajectories](asymptotics-of-controlled-sir-trajectories.md)

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Theorem 2.6. <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis, 31(4), 2024.
