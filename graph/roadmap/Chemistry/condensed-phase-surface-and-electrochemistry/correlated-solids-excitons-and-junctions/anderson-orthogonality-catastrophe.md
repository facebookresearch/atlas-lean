# Anderson Orthogonality Catastrophe

The ground states of a large noninteracting Fermi gas with and without a localized potential become orthogonal as the system grows: their overlap decays as a power of the system size, with exponent fixed by the scattering phase shifts at the Fermi energy.

Let $d\ge1$, $\Lambda_L=(-L/2,L/2)^{d}$, and let $H_L=-\Delta$ and $H'_L=-\Delta+V$ act on $L^{2}(\Lambda_L)$ with Dirichlet boundary conditions, where $V\ge0$ is bounded, measurable and compactly supported. Fix a Fermi energy $E>0$, let $N_L$ be the number of eigenvalues of $H_L$ not exceeding $E$, and let $\Phi_L$ and $\Psi_L$ be the $N_L$-fermion ground states (Slater determinants of the $N_L$ lowest eigenfunctions) of $H_L$ and $H'_L$. Let $S(E)$ be the on-shell scattering matrix of the pair $(-\Delta,-\Delta+V)$ on $L^{2}(\mathbb R^{d})$, acting on $L^{2}(S^{d-1})$, $T(E)=S(E)-1$, and

$$
\gamma(E)=\frac{1}{\pi^{2}}\Big\|\arcsin\frac{|T(E)|}{2}\Big\|_{\rm HS}^{2},
$$

with $\|\cdot\|_{\rm HS}$ the Hilbert–Schmidt norm.

**Theorem.** For Lebesgue-almost every $E>0$,

$$
\big|\langle\Phi_L,\Psi_L\rangle\big|^{2}\le L^{-\gamma(E)+o(1)}\qquad(L\to\infty).
$$

In particular the overlap tends to $0$ whenever $T(E)\neq0$. If $d=3$ and $V$ is spherically symmetric with phase shifts $\delta_l(E)$, taken modulo $\pi$ in $(-\pi/2,\pi/2]$, then

$$
\gamma(E)=\frac{1}{\pi^{2}}\sum_{l=0}^{\infty}(2l+1)\,\delta_l(E)^{2},
$$

which is Anderson's exponent; Anderson predicted that the bound is attained, $|\langle\Phi_L,\Psi_L\rangle|^{2}=L^{-\gamma(E)+o(1)}$.

Since $N_L$ grows like $L^{d}$, the decay is $N_L^{-\gamma/d}$ in terms of particle number; Anderson's heuristic $N^{-\gamma}$ for the squared overlap refers to the number of radial states per angular-momentum channel, which grows like $L$.

## Context

The orthogonality catastrophe underlies the X-ray edge singularity in core-level spectroscopy of metals, the Kondo problem, and the power-law response of electron systems to sudden local perturbations such as charge transfer at metal surfaces.

## Depends on

None.

## Proof depends on

None.

## Expansion

The overlap of two Slater determinants is the determinant of the $N_L\times N_L$ matrix of one-particle overlaps, and $\log|\det|^{2}$ is bounded above by a trace functional involving the spectral projections of $H_L$ and $H'_L$ below $E$. This trace is controlled by the spectral shift function and the off-diagonal blocks of the difference of the two Fermi projections, whose asymptotics as $L\to\infty$ are expressed through the spectral representation of the scattering matrix; the logarithmic growth of $\mathrm{tr}$ of a function of this difference produces the factor $\log L$ with coefficient $\gamma(E)$. The phase-shift formula follows because $|T|/2$ has eigenvalues $|\sin\delta_l|$ with multiplicity $2l+1$. Prerequisites are determinant identities for Slater overlaps, stationary scattering theory with the on-shell scattering matrix, finite-volume approximation of Fermi projections, and Szegő-type trace asymptotics.

## Sources

- P. W. Anderson, Infrared catastrophe in Fermi gases with local scattering potentials, Phys. Rev. Lett. 18 (1967) 1049–1051. [doi:10.1103/PhysRevLett.18.1049](https://doi.org/10.1103/PhysRevLett.18.1049)
- M. Gebert, H. Küttler, P. Müller, P. Otte, The exponent in the orthogonality catastrophe for Fermi gases, J. Spectral Theory 6 (2016) 643–683. [doi:10.4171/JST/135](https://doi.org/10.4171/JST/135)
