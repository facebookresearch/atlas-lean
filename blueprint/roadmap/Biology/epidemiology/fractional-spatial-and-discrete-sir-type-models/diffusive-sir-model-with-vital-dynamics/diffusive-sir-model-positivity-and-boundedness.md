# Diffusive SIR model: positivity and boundedness

This page concerns the sign and the long-time size of the solutions of a diffusive SIR model with recruitment and natural death on a bounded domain with no-flux boundary. It asks whether the densities stay meaningful and whether the total population stays controlled.

**Model.** On a bounded domain $\Omega\subset\mathbb R^m$ with smooth boundary, let $S(t,x),I(t,x),R(t,x)$ be the local densities of susceptible, infected and removed individuals at time $t\ge0$ and position $x\in\Omega$, with common diffusion (mobility) rate $\varepsilon>0$, recruitment $\Lambda>0$, transmission $\beta>0$, recovery $\gamma>0$, natural death $\mu>0$ and a constant intervention factor $\Theta\in(0,1]$:

$$\begin{aligned}
\partial_t S&=\varepsilon\Delta S+\Lambda-\beta\Theta SI-\mu S,\\
\partial_t I&=\varepsilon\Delta I+\beta\Theta SI-(\gamma+\mu)I,\\
\partial_t R&=\varepsilon\Delta R+\gamma I-\mu R,
\end{aligned}$$

with nonnegative, not identically zero initial data $S(0,\cdot),I(0,\cdot),R(0,\cdot)$ and homogeneous Neumann conditions $\partial_n S=\partial_n I=\partial_n R=0$ on $\partial\Omega$. Here $\Delta$ is the Laplacian in $x$ and $\partial_n$ is the outward normal derivative on the boundary $\partial\Omega$. Let $N(t,x)=S(t,x)+I(t,x)+R(t,x)$ be the total density.

**Theorem.** Let $(S,I,R)$ solve the system above with these initial and boundary conditions. Solutions stay nonnegative, and $N=S+I+R$ satisfies $\limsup_{t\to\infty}\sup_{x\in\Omega}N(t,x)\le\Lambda/\mu$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Li R, Song Y, Wang H, Jiang GP, Xiao M, "Reactive-diffusion epidemic model on human mobility networks: Analysis and applications to COVID-19 in China", Physica A 2022 Nov 21;609:128337, Theorem 1 (Section 3.1), <https://doi.org/10.1016/j.physa.2022.128337>, PMCID PMC9677564.
