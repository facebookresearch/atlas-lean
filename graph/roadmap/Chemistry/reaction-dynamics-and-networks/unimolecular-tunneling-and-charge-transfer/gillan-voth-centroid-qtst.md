# Gillan–Voth Centroid Quantum Transition-State Theory

Centroid quantum transition-state theory gives the rate as half the mean thermal speed times the path-integral centroid density at the barrier over the reactant partition function; it reduces to classical transition-state theory as $\hbar\to 0$ and is exact for a parabolic barrier above crossover.

Let a particle of mass $m>0$ move in one dimension in a potential $V$ with a barrier top at $q^*$, and let $\beta=1/(k_BT)>0$. For closed imaginary-time paths $x:[0,\beta\hbar]\to\mathbb{R}$ with Euclidean action $S_E[x]=\int_0^{\beta\hbar}\big[\tfrac12m\dot x^2+V(x)\big]\,d\tau$, let the centroid be $\bar x=(\beta\hbar)^{-1}\int_0^{\beta\hbar}x\,d\tau$, and define the centroid density

$$
\rho_c(q)=\oint\mathcal{D}x\;\delta(q-\bar x)\,e^{-S_E[x]/\hbar},
$$

normalized so that $\int_{\mathbb{R}}\rho_c(q)\,dq=\mathrm{Tr}\,e^{-\beta\hat H}$ whenever the trace is finite, with centroid free energy $F_c(q)=-k_BT\ln\rho_c(q)$ in units in which $\rho_c$ is a density. Let $Q_r>0$ be the reactant partition function. The centroid rate is

$$
k_c=\frac{1}{\sqrt{2\pi\beta m}}\,\frac{\rho_c(q^*)}{Q_r}=\frac{1}{\sqrt{2\pi\beta m}}\,\frac{e^{-\beta F_c(q^*)}}{Q_r}.
$$

**Statement.** (i) Classical limit: if $V$ is smooth with bounded derivatives, then $\rho_c(q)=\sqrt{m/(2\pi\beta\hbar^2)}\,e^{-\beta V(q)}\,(1+O(\hbar^2))$ as $\hbar\to 0$ at fixed $\beta$, so $k_cQ_r\to(k_BT/h)\,e^{-\beta V(q^*)}$, the one-dimensional classical transition-state rate.

(ii) Parabolic barrier: if $V(q)=V_0-\tfrac12m\omega_b^2(q-q^*)^2$ with $\omega_b>0$ and $u=\beta\hbar\omega_b\in(0,2\pi)$, then

$$
\rho_c(q)=\sqrt{\frac{m}{2\pi\beta\hbar^2}}\,\frac{u/2}{\sin(u/2)}\,e^{-\beta V(q)},\qquad k_cQ_r=\frac{k_BT}{h}\,e^{-\beta V_0}\,\frac{u/2}{\sin(u/2)}=\frac1h\int_{\mathbb{R}}P(E)\,e^{-\beta E}\,dE,
$$

where $P(E)$ is the exact parabolic transmission probability, so $k_c$ equals the exact quantum thermal flux through the parabolic barrier at every temperature above $T_c=\hbar\omega_b/(2\pi k_B)$.

## Context

Centroid transition-state theory is a widely used route to quantum rates of proton and hydrogen transfer in condensed phases, since the centroid free energy is computable by path-integral simulation. Voth, Chandler and Miller placed it within a formulation of quantum transition-state theory with dynamical corrections.

## Depends on

- [Wigner Leading-Order Tunneling Correction](wigner-tunneling-correction.md)

## Proof depends on

- [Wigner Leading-Order Tunneling Correction](wigner-tunneling-correction.md)

## Expansion

Expanding paths in Fourier modes about the centroid separates the centroid from the fluctuation modes with frequencies $\omega_n=2\pi n/(\beta\hbar)$, $n\ge 1$. For a quadratic potential the fluctuation integral is Gaussian and gives the factor $\prod_{n\ge 1}\omega_n^2/(\omega_n^2-\omega_b^2)=(u/2)/\sin(u/2)$ for $u<2\pi$, by the Euler product for the sine; matching with the parabolic thermal flux uses the Wigner–Bell integral. For general smooth $V$, the Feynman–Hibbs effective potential gives the $O(\hbar^2)$ expansion of $\rho_c$. Prerequisites are a rigorous definition of the centroid-constrained path integral (for instance as the limit of discretized ring polymers), the Euler product for $\sin$, and semiclassical expansion estimates for constrained Wiener integrals.

## Sources

- [M. J. Gillan, Quantum-classical crossover of the transition rate in the damped double well, J. Phys. C: Solid State Phys. 20 (1987) 3621–3641](https://doi.org/10.1088/0022-3719/20/24/005)
- [G. A. Voth, D. Chandler and W. H. Miller, Rigorous formulation of quantum transition state theory and its dynamical corrections, J. Chem. Phys. 91 (1989) 7749–7760](https://doi.org/10.1063/1.457242)
