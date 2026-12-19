# Parametric subharmonic instability of monochromatic internal waves

Given a resonant decay triad with nonzero three-wave coupling, a monochromatic plane internal gravity wave of frequency $\omega_0 \in (2|f|, N)$ is linearly unstable to infinitesimal triad perturbations, with exact subharmonic decay ($\omega_0/2 > |f|$) restricted to latitudes $|\phi| < \arcsin(\omega_0 / (4\Omega_E))$.

**Theorem.** Let $N > |f| \ge 0$, and consider a finite-amplitude monochromatic plane internal gravity wave with wavevector $k_0 \in \mathbb{R}^3 \setminus \{0\}$, canonical complex amplitude $A_0 \ne 0$, and frequency $\omega_0 = \omega(k_0) \in (2|f|, N)$ (so that $\omega_0 / 2 > |f|$ lies inside the propagating internal-wave band). Let $(k_1, k_2, k_0) \in \mathcal{R}_3(\omega)$ be a resonant decay triad with $k_1 + k_2 = k_0$ and $\omega(k_1) + \omega(k_2) = \omega_0$, and let $V^{k_0}_{12} \ne 0$ be the corresponding Boussinesq three-wave interaction coefficient.

1. **Exponential triad growth:** Linearizing the canonical three-wave amplitude equations around the pump wave $a_{k_0}(t) = A_0 e^{-\mathrm{i}\omega_0 t}$ yields the coupled system

    $$
    \frac{d b_1}{dt} = -2\mathrm{i} (V^{k_0}_{12})^* A_0 b_2^*, \qquad \frac{d b_2}{dt} = -2\mathrm{i} (V^{k_0}_{12})^* A_0 b_1^*
    $$

    for the slowly varying perturbation envelopes $b_j(t) = a_{k_j}(t) e^{\mathrm{i}\omega_j t}$, whose eigenvalues are $\sigma = \pm 2 |V^{k_0}_{12}| |A_0| \in \mathbb{R}$, producing exponential growth at rate $\sigma_+ = 2|V^{k_0}_{12}||A_0| > 0$.

2. **Subharmonic latitude cutoff:** On a rotating planet with $f = 2\Omega_E \sin\phi$ ($\Omega_E > 0$, latitude $\phi \in [-\pi/2, \pi/2]$) and pump frequency satisfying $0 < \omega_0 < 4\Omega_E$, the propagation constraint $\omega_0 / 2 > |f|$ restricts exact subharmonic decay ($\omega_1 = \omega_2 = \omega_0/2$) to latitudes $|\phi| < \arcsin(\omega_0 / (4\Omega_E))$.

## Depends on

- [Existence of exact resonant triads for internal gravity waves](internal-gravity-wave-resonant-triads.md)
- [Canonical Hamiltonian wave system and interaction kernels](../../../Physics/waves-and-acoustics/weak-wave-turbulence/canonical-hamiltonian-wave-system.md)

## Proof depends on

- [Existence of exact resonant triads for internal gravity waves](internal-gravity-wave-resonant-triads.md)
- [Canonical Hamiltonian wave system and interaction kernels](../../../Physics/waves-and-acoustics/weak-wave-turbulence/canonical-hamiltonian-wave-system.md)

## Sources

- C. H. McComas and F. P. Bretherton, *Resonant interaction of oceanic internal waves*, J. Geophys. Res. 82(9) (1977), 1397–1412, Section 3, [DOI:10.1029/jc082i009p01397](https://doi.org/10.1029/jc082i009p01397).
- P. Müller, G. Holloway, F. Henyey, and N. Pomphrey, *Nonlinear interactions among internal gravity waves*, Rev. Geophys. 24(3) (1986), 493–536, Section 3.2, [DOI:10.1029/rg024i003p00493](https://doi.org/10.1029/rg024i003p00493).
