# Kawai-Parrondo-Van den Broeck Dissipation as Relative Entropy

For a Hamiltonian system driven from canonical equilibrium, the mean dissipated work equals $k_{B}T$ times the relative entropy between the forward phase-space density and the time-reversed backward density at any common intermediate time.

Let $\Gamma=(q,p)\in\mathbb{R}^{2N}$, $\Gamma^{*}=(q,-p)$, $\beta=1/(k_{B}T)>0$, and let $H(\Gamma,\lambda)$ be $C^{2}$ in $\Gamma$, $C^{1}$ in $\lambda$, even in momenta ($H(\Gamma^{*},\lambda)=H(\Gamma,\lambda)$), with $Z(\lambda)=\int e^{-\beta H(\Gamma,\lambda)}d\Gamma<\infty$ and a globally defined Hamiltonian flow for each $C^{1}$ protocol. Let $F(\lambda)=-\beta^{-1}\ln Z(\lambda)$ and $\rho_{\mathrm{eq}}(\Gamma;\lambda)=e^{-\beta(H(\Gamma,\lambda)-F(\lambda))}$. Fix a $C^{1}$ protocol $\lambda:[0,\tau]\to\mathbb{R}$. The forward density $\rho_{F}(\cdot,t)$ evolves by Liouville's equation for $H(\cdot,\lambda(t))$ from $\rho_{\mathrm{eq}}(\cdot;\lambda(0))$; the backward density $\rho_{R}(\cdot,s)$ evolves for $H(\cdot,\lambda(\tau-s))$ from $\rho_{\mathrm{eq}}(\cdot;\lambda(\tau))$. Set $\tilde\rho_{R}(\Gamma,t)=\rho_{R}(\Gamma^{*},\tau-t)$, let $W=H(\Gamma_{\tau},\lambda(\tau))-H(\Gamma_{0},\lambda(0))$ be the work along a forward trajectory, $\Delta F=F(\lambda(\tau))-F(\lambda(0))$, and assume $\langle|W|\rangle<\infty$. Then for every $t\in[0,\tau]$

$$
\langle W\rangle-\Delta F=k_{B}T\,D\big(\rho_{F}(\cdot,t)\,\big\|\,\tilde\rho_{R}(\cdot,t)\big)\ge0,
$$

where $D(f\|g)=\int f\ln(f/g)\,d\Gamma$ and the average is over forward trajectories.

## Context

The identity locates dissipation in the statistical distinguishability of a process from its time reverse, giving a phase-space meaning to the arrow of time and to the free-energy cost of finite-time molecular processes.

## Depends on

None.

## Proof depends on

None.

## Expansion

Both $\rho_{F}(\cdot,t)$ and $\tilde\rho_{R}(\cdot,t)$ are transported by the same volume-preserving forward Hamiltonian flow, because momentum reversal conjugates the backward flow to the inverse forward flow when $H$ is even in momenta; hence the relative entropy is independent of $t$. At $t=\tau$, $\tilde\rho_{R}(\cdot,\tau)=\rho_{\mathrm{eq}}(\cdot;\lambda(\tau))$, and Liouville's theorem gives $\int\rho_{F}\ln\rho_{F}$ at time $\tau$ equal to its value at time $0$; expanding $\ln\rho_{\mathrm{eq}}$ yields $\beta(\langle W\rangle-\Delta F)$. Key sub-lemmas: Liouville's theorem for time-dependent Hamiltonian flows, invariance of relative entropy under a common measure-preserving bijection, the time-reversal conjugation identity, and Gibbs' inequality.

## Sources

- [R. Kawai, J. M. R. Parrondo and C. Van den Broeck, Dissipation: the phase-space perspective, Phys. Rev. Lett. 98 (2007) 080602](https://doi.org/10.1103/PhysRevLett.98.080602)
