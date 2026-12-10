# Dispersion relation for age-structured fronts

This page concerns travelling fronts of an age-structured model of motile, dividing cells. It asks which condition links the speed of a front to the decay rate of its low-density leading edge, and how this condition fixes the minimal wave speed.

**Setting.** Let $u(a,x,t)$ be the density of motile cells of age $a$ (time since last division) at $x\in\mathbb R$, with total density $P=\int_0^\infty u\,da$. Cells age at unit rate, diffuse with coefficient $\kappa>0$, die at rate $\mu(a,P)\ge0$ and divide at rate $\beta(a,P)\ge0$, each division producing two newborn cells:

$$\partial_tu+\partial_au=\kappa\,\partial_x^2u-\big[\mu(a,P)+\beta(a,P)\big]u,\qquad u(0,x,t)=2\int_0^\infty\beta(a,P)\,u(a,x,t)\,da .$$

A travelling front $u=\phi(a,x-ct)$ moves at constant speed $c>0$. Its leading edge is the region where $P\to0$, so the rates there take their low-density values $\mu(a,0)$ and $\beta(a,0)$. At the leading edge, $\lambda>0$ is the spatial decay rate of the front and $A(a)$ is its age profile.

**Theorem.** Travelling fronts $u=\phi(a,x-ct)$ with leading edge $\phi\sim A(a)e^{-\lambda(x-ct)}$, $\lambda>0$, have age profile $A(a)=A(0)\exp\big(-\int_0^a(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0))\,ds\big)$ and must satisfy $1=2\int_0^\infty\beta(a,0)\exp\Big[-\int_0^a\big(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0)\big)\,ds\Big]da$. The minimal wave speed $c_{\min}$ is the least $c>0$ for which some $\lambda>0$ solves it.

## Expansion

At the leading edge $P\to0$, so the system linearizes. The exponential ansatz turns the transport equation into a linear ODE in age, and the renewal condition becomes the dispersion relation.

## Sources

- Stéphanie M. C. Abo, Ruth E. Baker, "Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models", arXiv:2511.17279 (2025), Section 5.2, Eqs. (5.6)–(5.9), <https://doi.org/10.48550/arXiv.2511.17279>.
