# Wannier–Mott Hydrogenic Exciton Spectrum

For an electron and a hole with isotropic parabolic bands attracting through a statically screened Coulomb potential, the bound exciton levels form a hydrogenic Rydberg series $E_g-R^{*}/n^{2}$ plus the center-of-mass kinetic energy, with effective Rydberg set by the reduced mass and dielectric constant.

Use Gaussian units. Let $E_g>0$ be the band gap, $m_e,m_h>0$ the electron and hole effective masses, $\varepsilon>0$ the static dielectric constant and $e>0$ the elementary charge. Put $M=m_e+m_h$ and $\mu=m_em_h/M$. The effective-mass exciton Hamiltonian on $L^{2}(\mathbb R^{3}\times\mathbb R^{3})$ is

$$
H=E_g-\frac{\hbar^{2}}{2m_e}\Delta_{e}-\frac{\hbar^{2}}{2m_h}\Delta_{h}-\frac{e^{2}}{\varepsilon\,|\mathbf r_e-\mathbf r_h|} .
$$

Define the effective Rydberg and Bohr radius

$$
R^{*}=\frac{\mu e^{4}}{2\hbar^{2}\varepsilon^{2}},\qquad a^{*}=\frac{\varepsilon\hbar^{2}}{\mu e^{2}} .
$$

**Theorem.** $H$ is unitarily equivalent to a direct integral over total momentum $\hbar\mathbf K\in\mathbb R^{3}$ of the operators $E_g+\hbar^{2}|\mathbf K|^{2}/(2M)+h_{\rm rel}$, where $h_{\rm rel}=-\frac{\hbar^{2}}{2\mu}\Delta_{\mathbf r}-\frac{e^{2}}{\varepsilon|\mathbf r|}$ acts on the relative coordinate $\mathbf r=\mathbf r_e-\mathbf r_h$. The discrete spectrum of $h_{\rm rel}$ consists exactly of the eigenvalues $-R^{*}/n^{2}$, $n=1,2,3,\dots$, each of multiplicity $n^{2}$, and its essential spectrum is $[0,\infty)$. Hence the exciton bands are

$$
E_n(\mathbf K)=E_g-\frac{R^{*}}{n^{2}}+\frac{\hbar^{2}|\mathbf K|^{2}}{2M},\qquad n\ge1,
$$

below the electron–hole continuum $E_g+\hbar^{2}|\mathbf K|^{2}/(2M)+[0,\infty)$, and the ground-state relative wavefunction is $(\pi a^{*3})^{-1/2}e^{-|\mathbf r|/a^{*}}$.

## Context

The Wannier–Mott series governs near-gap optical absorption of inorganic semiconductors and sets exciton binding energies and radii; in many-body theory it is recovered from the Bethe–Salpeter equation for the electron–hole pair in the effective-mass, statically screened limit.

## Depends on

None.

## Proof depends on

None.

## Expansion

The linear change of variables to center-of-mass and relative coordinates is unitary and separates the kinetic energy into $-\hbar^{2}\Delta_{\mathbf R}/(2M)-\hbar^{2}\Delta_{\mathbf r}/(2\mu)$; partial Fourier transform in $\mathbf R$ gives the direct-integral decomposition. Rescaling lengths by $a^{*}$ and energies by $2R^{*}$ maps $h_{\rm rel}$ to the hydrogen Hamiltonian in atomic units, whose spectrum $-1/(2n^{2})$ with multiplicity $n^{2}$ and essential spectrum $[0,\infty)$ are classical. Prerequisites are the self-adjointness of the Coulomb Hamiltonian (Kato–Rellich), the explicit hydrogen spectrum with its degeneracy, the HVZ-type identification of the essential spectrum, and the Bethe–Salpeter reduction to this effective Hamiltonian, which is a separate approximation argument.

## Sources

- G. H. Wannier, The structure of electronic excitation levels in insulating crystals, Phys. Rev. 52 (1937) 191–197. [doi:10.1103/PhysRev.52.191](https://doi.org/10.1103/PhysRev.52.191)
- W. Hanke, L. J. Sham, Many-particle effects in the optical spectrum of a semiconductor, Phys. Rev. B 21 (1980) 4656–4673. [doi:10.1103/PhysRevB.21.4656](https://doi.org/10.1103/PhysRevB.21.4656)
