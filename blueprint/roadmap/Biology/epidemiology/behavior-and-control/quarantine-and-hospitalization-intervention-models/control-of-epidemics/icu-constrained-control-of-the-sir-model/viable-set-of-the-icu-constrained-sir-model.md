# Viable set of the ICU-constrained SIR model

This page describes the set of initial epidemic states of the controlled SIR model from which some admissible contact-reducing control can keep the infectious density at or below an intensive-care-unit (ICU) capacity for all time.

**Model.** Normalized susceptible and infectious densities $s,i$ evolve under a contact-reducing control $u(t)\in[0,u_{\max}]$, $0\le u_{\max}<\beta$:

$$\dot s=-(\beta-u)\,s\,i,\qquad \dot i=(\beta-u)\,s\,i-\gamma i,\qquad s(0)=s_0,\ i(0)=i_0,$$

with $\beta,\gamma>0$, on the triangle $\mathbb T=\{(s,i)\in(0,1]^2:\ s+i\le1\}$, which is invariant. Here $\beta$ is the infection rate, $\gamma$ the recovery rate, $u_{\max}$ the largest control effort and $(s_0,i_0)\in\mathbb T$ the initial state. An admissible control is a measurable function $u:[0,\infty)\to[0,u_{\max}]$. An ICU capacity $i_M\in(0,1)$ imposes $i(t)\le i_M$ for all $t\ge0$.

For a constant $c\in[0,u_{\max}]$, let $\sigma_c=\gamma/(\beta-c)$ and

$$\Phi_c(s)=\begin{cases} i_M, & 0<s<\sigma_c,\\ \sigma_c+i_M-s+\sigma_c\log(s/\sigma_c), & s\ge\sigma_c,\end{cases}$$

where $\log$ is the natural logarithm. $\Phi_{\max}$ corresponds to $c=u_{\max}$.

**Theorem.** Let $\mathcal B$ (viable set) be the initial states $(s_0,i_0)\in\mathbb T$ for which some admissible control keeps $i\le i_M$ forever. Then

$$\mathcal B=\{(s,i)\in\mathbb T:\ 0<i\le\Phi_{\max}(s)\}.$$

## Expansion

Under a constant control $c$ the quantity $s+i-\sigma_c\log s$ is conserved, so trajectories are the level curves of the SIR first integral and $i$ peaks exactly when $s=\sigma_c$. The boundary curve $\Phi_c$ for $s\ge\sigma_c$ is the level curve whose peak value is $i_M$; for $s<\sigma_c$, $i$ is already decreasing, so $i\le i_M$ suffices. Larger $c$ gives flatter level curves ("laminar flow": trajectories under different constant controls do not cross in the wrong direction), so applying $u_{\max}$ from below $\Phi_{\max}$ keeps the trajectory below $i_M$, while from above $\Phi_{\max}$ even the strongest control overshoots. The integro-differential identity $s+i-s_0-i_0=\gamma\int_0^t\frac{\dot s}{(\beta-u)s}$ is the time-varying version of the first integral.

## Depends on

- [Solutions of the Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

- [Solutions of the Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Asymptotics of controlled SIR trajectories](asymptotics-of-controlled-sir-trajectories.md)

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Theorem 3.2. <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis, 31(4), 2024.
