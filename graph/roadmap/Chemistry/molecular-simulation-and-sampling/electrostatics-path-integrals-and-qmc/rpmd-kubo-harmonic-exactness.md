# RPMD Preserves the Quantum Boltzmann Distribution and Is Exact for Harmonic Systems

Ring-polymer molecular dynamics conserves the discretized quantum Boltzmann distribution, so its correlation functions are stationary, have the Kubo symmetry, and are exact at $t=0$ as $P\to\infty$. For a harmonic oscillator and observables linear in position and momentum, they equal the exact Kubo-transformed correlation for all $t$ and every $P$.

Consider one degree of freedom with mass $m>0$, a potential $V\in C^2(\mathbb{R})$ bounded below with $e^{-\beta V}$ integrable, the Hamiltonian $\hat H=\hat p^2/(2m)+V(\hat q)$ with $e^{-\beta\hat H}$ trace class, and $Z=\operatorname{Tr}e^{-\beta\hat H}$. For operators $\hat A,\hat B$ the Kubo-transformed correlation function is

$$
K_{AB}(t)=\frac{1}{\beta Z}\int_0^\beta\operatorname{Tr}\Bigl(e^{-(\beta-\lambda)\hat H}\hat Ae^{-\lambda\hat H}e^{\mathrm{i}\hat Ht/\hbar}\hat Be^{-\mathrm{i}\hat Ht/\hbar}\Bigr)d\lambda .
$$

For an integer $P\ge1$ put $\beta_P=\beta/P$, and on $(\mathbf{p},\mathbf{q})\in\mathbb{R}^P\times\mathbb{R}^P$ with $q_{P+1}=q_1$ define the ring-polymer Hamiltonian

$$
H_P(\mathbf{p},\mathbf{q})=\sum_{k=1}^P\Bigl(\frac{p_k^2}{2m}+\frac{m}{2\beta_P^2\hbar^2}(q_k-q_{k+1})^2+V(q_k)\Bigr).
$$

Let $\Phi_t$ be its Hamiltonian flow, assumed global, and let $\langle\cdot\rangle_P$ be expectation under the probability density proportional to $e^{-\beta_PH_P}$. For phase-space functions $A(p,q)$ and $B(p,q)$ put $A_P=\frac1P\sum_kA(p_k,q_k)$ and define the RPMD correlation function $C^{(P)}_{AB}(t)=\langle A_P\cdot(B_P\circ\Phi_t)\rangle_P$.

**Theorem.** (a) The density $e^{-\beta_PH_P}$ is invariant under $\Phi_t$ for all $t$. Hence $C^{(P)}_{AB}(-t)=C^{(P)}_{BA}(t)$, matching the exact identity $K_{AB}(-t)=K_{BA}(t)$.

(b) If $A$ and $B$ depend on position only and are bounded and continuous, then $C^{(P)}_{AB}(0)\to K_{AB}(0)$ as $P\to\infty$.

(c) If $V(q)=\frac12m\omega^2q^2$ with $\omega>0$, and $A,B\in\{q,p\}$ (or any real linear combinations of them), then for every $P\ge1$ and every $t\in\mathbb{R}$

$$
C^{(P)}_{AB}(t)=K_{AB}(t);
$$

for example $C^{(P)}_{qq}(t)=\frac{\cos\omega t}{\beta m\omega^2}$ and $C^{(P)}_{pp}(t)=\frac{m\cos\omega t}{\beta}$.

## Context

Ring-polymer molecular dynamics is a widely used method for approximate quantum rate constants and spectra in condensed phases. These exactness properties, namely the conserved quantum Boltzmann distribution, the correct $t=0$ limit and exact harmonic dynamics, are the main theoretical guarantees behind it, and the agreement extends to leading short-time behaviour.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) is Liouville's theorem plus conservation of $H_P$, and the symmetry follows by stationarity, substituting $(\mathbf{p},\mathbf{q})\mapsto\Phi_{-t}(\mathbf{p},\mathbf{q})$. Part (b) writes $C^{(P)}_{AB}(0)=\frac1P\sum_j\langle A(q_1)B(q_{1+j})\rangle_P$, identifies $\langle A(q_1)B(q_{1+j})\rangle_P$ with the primitive Trotter approximation of the imaginary-time correlation $Z^{-1}\operatorname{Tr}(e^{-(\beta-j\beta_P)\hat H}Ae^{-j\beta_P\hat H}B)$, and uses Trotter convergence with a Riemann sum in $\lambda$. For (c), the centroid $(\bar p,\bar q)$ decouples from the internal normal modes and evolves as a classical oscillator of frequency $\omega$. Its stationary variances are $\langle\bar q^2\rangle_P=1/(\beta m\omega^2)$ and $\langle\bar p^2\rangle_P=m/\beta$ for every $P$, which match the exact Kubo-transformed oscillator correlations. Prerequisites: Liouville's theorem for smooth Hamiltonian flows, the Trotter product formula in trace norm for Schrödinger operators, and the normal-mode decomposition of the ring polymer.

## Sources

- I. R. Craig, D. E. Manolopoulos, Quantum statistics and classical mechanics: Real time correlation functions from ring polymer molecular dynamics, J. Chem. Phys. 121 (2004) 3368-3373. [doi:10.1063/1.1777575](https://doi.org/10.1063/1.1777575)
- B. J. Braams, D. E. Manolopoulos, On the short-time limit of ring polymer molecular dynamics, J. Chem. Phys. 125 (2006) 124105. [doi:10.1063/1.2357599](https://doi.org/10.1063/1.2357599)
