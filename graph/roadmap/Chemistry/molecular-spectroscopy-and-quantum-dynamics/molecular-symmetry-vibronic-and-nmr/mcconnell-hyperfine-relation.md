# McConnell Hyperfine Spin-Density Relation

In a planar $\pi$ radical, first-order spin polarization of a C-H $\sigma$ bond makes the isotropic hyperfine coupling of the proton proportional to the $\pi$ spin density on its carbon, $a_{\mathrm H}=Q\rho_i$, with $Q$ a constant of the C-H fragment.

Consider a planar doublet radical ($S=M_S=\tfrac12$) whose $\pi$ ground state $\Psi_\pi$ has $\pi$ spin densities $\rho_j=2\langle\Psi_\pi|s^\pi_{j,z}|\Psi_\pi\rangle$ on carbon atoms $j$, so that $\sum_j\rho_j=1$. Assume: (i) each protonated carbon $i$ carries a C-H $\sigma$ bond whose two-electron ground state is a singlet $|\Phi_0\rangle$ with lowest local triplet excitations $|\Phi_T\rangle$ at energy $\Delta E>0$; (ii) the $\sigma$-$\pi$ interaction is a local exchange coupling $H'=-2K\sum_{\nu}s^\sigma_{\nu}\cdot s^\pi_{i}$ between the $\sigma$ electrons of fragment $i$ and the $\pi$ spin on atom $i$ (zero differential overlap, so no other atoms enter), with $K$ and $\Delta E$ the same for all fragments; (iii) the proton's isotropic coupling is $a_{\mathrm H}=\tfrac{2\mu_0}{3h}g_e\mu_Bg_{\mathrm H}\mu_N\,\varrho_s(R_{\mathrm H})$, where $\varrho_s$ is the electron spin density (normalized per unit $2M_S$) at the proton. Then to first order in $K/\Delta E$,

$$
a_{\mathrm H_i}=Q\,\rho_i,
$$

where $Q$ depends only on $K$, $\Delta E$ and the fragment orbitals, not on $i$ or on the rest of the radical. Consequently, if every carbon bears one proton, the total width of the proton hyperfine spectrum, $\sum_i|a_{\mathrm H_i}|$, equals $|Q|\sum_i|\rho_i|$, and equals $|Q|$ when all $\rho_i\ge0$.

## Context

The McConnell relation turns proton ESR splittings of aromatic radicals into maps of unpaired-electron distribution and remains the standard bridge between hyperfine spectra and $\pi$-electron theory; empirically $Q\approx-23$ G.

## Depends on

None.

## Proof depends on

None.

## Expansion

First-order perturbation theory mixes $|\Phi_T\rangle$ into the $\sigma$ singlet with amplitude proportional to $K\langle s^\pi_{i,z}\rangle/\Delta E$; projecting $H'$ onto $\Psi_\pi$ replaces $s^\pi_i$ by its expectation value, which by the Wigner-Eckart theorem is $\tfrac12\rho_i$ along the quantization axis. The induced $\sigma$ spin density at the proton is therefore linear in $\rho_i$, with a coefficient fixed by fragment matrix elements, which gives $Q$; the sign of $Q$ (negative for C-H) follows from the relative orbital weights in $\Phi_T$. The width statement sums absolute values and uses $\sum_j\rho_j=1$. Prerequisites are a precise valence-bond or configuration-interaction model of the C-H fragment, Rayleigh-Schrodinger perturbation theory of spin densities, and the Fermi-contact formula.

## Sources

- H. M. McConnell, Indirect Hyperfine Interactions in the Paramagnetic Resonance Spectra of Aromatic Free Radicals, J. Chem. Phys. 24, 764-766 (1956), [doi:10.1063/1.1742605](https://doi.org/10.1063/1.1742605)
