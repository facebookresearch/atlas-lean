# Zak Phase and King-Smith–Vanderbilt Berry-Phase Polarization Formula

The electronic polarization of a band insulator equals a Brillouin-zone integral of the Berry connection of the occupied bands, well defined modulo a lattice quantum, and its adiabatic change equals the integrated current; with inversion symmetry the one-dimensional Zak phase is 0 or π.

Let $H_{\lambda} = \frac{1}{2m}(-i\hbar\nabla)^2 + V_{\lambda}$, $\lambda \in [0,1]$, be a $C^1$ family of one-electron Hamiltonians on $L^2(\mathbb{R}^3)$ with real, bounded potentials periodic with respect to a fixed Bravais lattice $\Gamma$ with cell volume $\Omega$ and dual lattice $\Gamma^{\ast}$. Assume that for every $\lambda$ exactly $N$ bands lie below a spectral gap containing the Fermi level, uniformly in $\lambda$, and let $f \in \{1,2\}$ be the spin degeneracy. Let $u_{n\mathbf{k}}^{\lambda}$, $n = 1, \dots, N$, be cell-periodic Bloch functions of the occupied bands, normalized on the unit cell, chosen smooth in $(\mathbf{k}, \lambda)$ and in the periodic gauge $u_{n,\mathbf{k}+\mathbf{G}}^{\lambda}(\mathbf{r}) = e^{-i\mathbf{G}\cdot\mathbf{r}} u_{n\mathbf{k}}^{\lambda}(\mathbf{r})$ for $\mathbf{G} \in \Gamma^{\ast}$; such a gauge exists whenever all Chern numbers of the occupied projection vanish. Define, with electron charge $-e$,

$$
\mathbf{P}(\lambda) = -\frac{fe}{(2\pi)^3} \sum_{n=1}^{N} \int_{\mathrm{BZ}} i\langle u_{n\mathbf{k}}^{\lambda} \vert \nabla_{\mathbf{k}} u_{n\mathbf{k}}^{\lambda} \rangle\, d^3k.
$$

1. (Gauge ambiguity.) Under any other smooth periodic gauge, namely a smooth unitary change $u_{n\mathbf{k}} \mapsto \sum_{m} u_{m\mathbf{k}}U_{mn}(\mathbf{k})$ with $U(\mathbf{k} + \mathbf{G}) = U(\mathbf{k})$, the value of $\mathbf{P}(\lambda)$ changes by an element of $\frac{fe}{\Omega}\Gamma$, the lattice of polarization quanta.
2. (King-Smith–Vanderbilt.) If $\lambda = \lambda(t)$ is varied slowly over a time interval $[0,T]$, the macroscopic adiabatic current density $\mathbf{j}(t)$ given by Thouless's first-order adiabatic perturbation theory satisfies

    $$
    \int_0^T \mathbf{j}(t)\, dt = \mathbf{P}(\lambda(T)) - \mathbf{P}(\lambda(0)),
    $$

    for the gauge chosen smooth along the path.

3. (Zak.) In one dimension with lattice constant $a$, for a single isolated band $u_k$ in periodic gauge, the Zak phase $\gamma = i\int_{-\pi/a}^{\pi/a} \langle u_k \vert \partial_k u_k\rangle\, dk$ is real and well defined modulo $2\pi$, and if the potential is inversion symmetric, $V(-x) = V(x)$, then $\gamma \equiv 0$ or $\gamma \equiv \pi \pmod{2\pi}$.

## Context

This is the foundation of the modern theory of polarization, used in electronic-structure codes to compute ferroelectric polarization, piezoelectric constants and Born effective charges. The Zak phase is the simplest topological invariant of a band and locates Wannier charge centers at inversion centers.

## Depends on

None.

## Proof depends on

None.

## Expansion

The gauge statement follows because a periodic unitary gauge change shifts the integrand by $\nabla_{\mathbf{k}}\arg\det U(\mathbf{k})$, whose integral over each closed cycle of the torus is $2\pi$ times an integer winding number. The current formula follows from Thouless's adiabatic expansion: to first order in $\dot\lambda$, the current density is $-\frac{fe}{(2\pi)^3}\sum_n \int_{\mathrm{BZ}} \dot\lambda\, \Omega_{\lambda\mathbf{k}}^{n}\, d^3k$ with Berry curvature $\Omega_{\lambda\mathbf{k}}^n = i(\langle \partial_\lambda u \vert \nabla_{\mathbf{k}}u\rangle - \langle \nabla_{\mathbf{k}} u \vert \partial_\lambda u\rangle)$, and integrating in time with Stokes' theorem in the $(\lambda,\mathbf{k})$ space yields the difference of Berry connections. For the Zak phase, inversion maps $u_k$ to a multiple of $u_{-k}$, which forces $\gamma \equiv -\gamma \pmod{2\pi}$. Prerequisites include smooth periodic Bloch gauges for trivial bundles, the adiabatic theorem with first-order corrections for gapped families, Stokes' theorem on $[0,1]\times\mathbb{T}^3$, and winding-number integrality.

## Sources

- [J. Zak, Berry's phase for energy bands in solids, Phys. Rev. Lett. 62 (1989) 2747–2750](https://doi.org/10.1103/PhysRevLett.62.2747)
- [R. D. King-Smith, D. Vanderbilt, Theory of polarization of crystalline solids, Phys. Rev. B 47 (1993) 1651–1654](https://doi.org/10.1103/PhysRevB.47.1651)
