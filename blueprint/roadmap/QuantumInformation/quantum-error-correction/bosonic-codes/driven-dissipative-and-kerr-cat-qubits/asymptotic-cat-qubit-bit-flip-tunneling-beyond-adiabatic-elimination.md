# Asymptotic cat-qubit bit-flip tunneling beyond adiabatic elimination

Beyond lowest-order adiabatic elimination, the exact asymptotic bit-flip rate $\gamma_X$ of dissipative and Kerr cat qubits is governed by non-perturbative spectral-gap and phase-space tunneling asymptotics, capturing the exponential exponent degradation from finite $\kappa_1/\kappa_2$, thermal heating, and higher-order nonlinearities.

Consider the full infinite-dimensional bosonic master equation $\dot{\rho} = \mathcal{L}_2(\rho) + \mathcal{L}_{\mathrm{noise}}(\rho)$ (or Kerr-cat dynamics with weak dissipation) on $\mathcal{T}_1(\ell^2(\mathbb{N}))$ at large amplitude $|\alpha| \gg 1$ without restricting to lowest-order projection onto $\mathcal{C}_\alpha$.

**(Frontier Umbrella Statement).** Under fixed physical noise ratios $\kappa_1 / \kappa_2 > 0$, $\kappa_\phi / \kappa_2 \ge 0$, and $n_{\mathrm{th}} \ge 0$ below the metastability threshold, the smallest nonzero $|\operatorname{Re}\lambda|$ eigenvalue $\gamma_X(\alpha)$ of the full Lindbladian (corresponding to bit-flip mixing between the two metastable coherent wells $|\pm\alpha\rangle$) is expected to satisfy a large-deviation / WKB-type exponential bound

$$
\gamma_X(\alpha) = \operatorname{poly}(|\alpha|)\, \exp\bigl(-c(\kappa_1/\kappa_2, \kappa_\phi/\kappa_2, n_{\mathrm{th}})\, |\alpha|^2\bigr)
$$

with an explicit positive exponent $c > 0$ approaching $2$ in the weak-perturbation overlap-limited regime (in contrast to the $4|\alpha|^2$ exponent of the strictly projected zero-temperature single-photon-loss model), whereas thermal heating, dephasing-induced excitations out of $\mathcal{C}_\alpha$, and higher-order resonator nonlinearities degrade $c$ and cap bit-flip suppression at large $|\alpha|^2$ (Chamberland et al. 2022, Section II; Lescanne et al. 2020; Grimm et al. 2020).

## Expansion

This is an umbrella frontier node. A complete expansion breaks it into concrete, self-contained results:

- **Spectral gap of the pure two-photon Lindbladian $\mathcal{L}_2$:** Rigorous lower bound on the convergence rate of $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ toward $\mathcal{S}(\mathcal{C}_\alpha)$ on weighted trace-class / Sobolev–Fock spaces as a function of $|\alpha|^2$ (building on Azouit–Sarlette–Rouchon 2016, Theorem 2).
- **Exact shifted-Fock / Liouvillian perturbation expansion for $\gamma_X$:** Explicit evaluation of the smallest nonzero $|\operatorname{Re}\lambda|$ eigenvalue of $\mathcal{L}_2 + \kappa_1(1 + n_{\mathrm{th}}) \mathcal{D}[a] + \kappa_1 n_{\mathrm{th}} \mathcal{D}[a^\dagger] + \kappa_\phi \mathcal{D}[\hat{n}]$ via the exact conserved invariant $J_{+-}$ and higher-order adiabatic elimination (Chamberland et al. 2022, Appendix A).
- **Kerr-cat double-well WKB tunneling and thermal activation:** Rigorous characterization of excited-level multiphoton transition rates in the Kerr-cat metapotential and the crossover between coherent tunneling and dissipative heating (Grimm et al. 2020; Puri et al. 2020).

## Depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Thermal excitation and cavity dephasing in stabilized cat qubits](thermal-and-dephasing-heating-effects-in-cat-qubits.md)

## Proof depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Thermal excitation and cavity dephasing in stabilized cat qubits](thermal-and-dephasing-heating-effects-in-cat-qubits.md)
- [Kerr-cat displaced-frame Hamiltonian and asymptotic energy gap](kerr-cat-displaced-frame-energy-gap.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section II and Appendix A. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
- R. Azouit, A. Sarlette and P. Rouchon, *Well-posedness and convergence of the Lindblad master equation for a quantum harmonic oscillator with multi-photon drive and damping*, ESAIM: COCV 22 (2016), 1353–1369. [https://doi.org/10.1051/cocv/2016050](https://doi.org/10.1051/cocv/2016050)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513. [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x)
