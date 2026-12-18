# Floquet-Shirley Periodic-Hamiltonian Theorem

Every solution of the Schrodinger equation for a time-periodic molecular Hamiltonian is a superposition of Floquet states with quasienergies, which are the eigenvalues of a time-independent Floquet operator on an extended Hilbert space; long-time averaged transition probabilities follow from its eigenvectors.

Let $N\ge1$, $\hbar>0$, $T>0$ and $\omega=2\pi/T$. Let $H(t)=H(t)^{\dagger}$ be a continuous $T$-periodic family of $N\times N$ matrices with propagator $U(t,s)$, $i\hbar\partial_tU(t,s)=H(t)U(t,s)$, $U(s,s)=\mathbf 1$. Let $\mathcal K=L^2(\mathbb R/T\mathbb Z)\otimes\mathbb C^N$ with inner product $\langle\!\langle f,g\rangle\!\rangle=\frac1T\int_0^T\langle f(t),g(t)\rangle\,dt$, and define the Floquet operator $\mathsf K=H(t)-i\hbar\,\partial_t$ on the periodic Sobolev functions $H^1(\mathbb R/T\mathbb Z)\otimes\mathbb C^N$. Write $|\alpha n\rangle\!\rangle=e^{in\omega t}|\alpha\rangle$ for an orthonormal basis $\{|\alpha\rangle\}$ of $\mathbb C^N$ and $n\in\mathbb Z$.

**Theorem.** (i) There are a $T$-periodic continuous unitary family $P(t)$ with $P(0)=\mathbf 1$ and a Hermitian matrix $H_F$ with $U(t,0)=P(t)e^{-iH_Ft/\hbar}$. If $H_F\chi_\gamma=\varepsilon_\gamma\chi_\gamma$ with $\{\chi_\gamma\}$ orthonormal, then $\phi_\gamma(t)=P(t)\chi_\gamma$ is $T$-periodic and every solution is $\psi(t)=\sum_\gamma a_\gamma e^{-i\varepsilon_\gamma t/\hbar}\phi_\gamma(t)$. (ii) $\mathsf K$ is self-adjoint with pure point spectrum $\{\varepsilon_\gamma+m\hbar\omega:\ \gamma=1,\dots,N,\ m\in\mathbb Z\}$ and orthonormal eigenbasis $|\gamma m\rangle\!\rangle=e^{im\omega t}\phi_\gamma$; thus quasienergies are defined modulo $\hbar\omega$. (iii) If $\varepsilon_\gamma-\varepsilon_{\gamma'}\notin\hbar\omega\mathbb Z$ for $\gamma\ne\gamma'$, then the transition probability averaged over the elapsed time and over the initial phase of the drive is

$$
\bar P_{\alpha\to\beta}=\lim_{\tau\to\infty}\frac{1}{\tau}\int_0^\tau\frac1T\int_0^T\big|\langle\beta|U(t_0+t,t_0)|\alpha\rangle\big|^2\,dt_0\,dt=\sum_{n\in\mathbb Z}\sum_{\gamma,l}\big|\langle\!\langle\beta n|\gamma l\rangle\!\rangle\big|^2\big|\langle\!\langle\gamma l|\alpha 0\rangle\!\rangle\big|^2 .
$$

## Context

Floquet theory is the basic framework for molecules in continuous-wave laser fields, multiphoton resonances and strong-field spectroscopy, replacing a time-dependent problem by a stationary eigenvalue problem for quasienergies.

## Depends on

None.

## Proof depends on

None.

## Expansion

Periodicity gives $U(t+T,0)=U(t,0)U(T,0)$; choosing a Hermitian logarithm $U(T,0)=e^{-iH_FT/\hbar}$ and setting $P(t)=U(t,0)e^{iH_Ft/\hbar}$ yields (i). For (ii), the unitary $(\mathcal Pf)(t)=P(t)f(t)$ on $\mathcal K$ conjugates $\mathsf K$ to $H_F-i\hbar\partial_t$, whose eigenbasis $e^{im\omega t}\chi_\gamma$ is explicit and complete by Fourier series. For (iii), expand $\langle\beta|\phi_\gamma(t)\rangle=\sum_n\langle\!\langle\beta n|\gamma0\rangle\!\rangle e^{in\omega t}$; the long-time average kills every cross term with $\gamma\ne\gamma'$ by the nonresonance hypothesis, Parseval gives the factor $\sum_n|\langle\!\langle\beta n|\gamma l\rangle\!\rangle|^2$ (independent of $l$), and averaging $|\langle\phi_\gamma(t_0)|\alpha\rangle|^2$ over $t_0$ gives $\sum_l|\langle\!\langle\gamma l|\alpha0\rangle\!\rangle|^2$. Prerequisites are existence of Hermitian logarithms of unitary matrices, self-adjointness of $-i\partial_t$ on the circle with Fourier completeness, and averaging lemmas for almost periodic functions.

## Sources

- [J. H. Shirley, Solution of the Schrodinger Equation with a Hamiltonian Periodic in Time, Phys. Rev. 138, B979-B987 (1965)](https://doi.org/10.1103/PhysRev.138.B979)
- [H. Sambe, Steady States and Quasienergies of a Quantum-Mechanical System in an Oscillating Field, Phys. Rev. A 7, 2203-2213 (1973)](https://doi.org/10.1103/PhysRevA.7.2203)
