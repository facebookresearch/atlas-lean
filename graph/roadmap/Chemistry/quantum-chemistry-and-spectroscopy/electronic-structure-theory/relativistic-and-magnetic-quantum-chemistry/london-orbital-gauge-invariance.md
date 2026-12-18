# Gauge-Origin Independence with London Orbitals

If every atomic basis function carries the field-dependent phase factor of London orbitals, all variational energies in a uniform magnetic field computed in that finite basis are exactly independent of the choice of gauge origin.

Use atomic units with electron charge $-1$, so a uniform field $\mathbf{B}\in\mathbb{R}^3$ with gauge origin $O\in\mathbb{R}^3$ has vector potential $A_O(r)=\frac12\mathbf{B}\times(r-O)$. For $N$ electrons let

$$
H(A)=\sum_{i=1}^{N}\Big[\tfrac12\big(p_i+A(r_i)\big)^2+\mathbf{B}\cdot s_i+v(r_i)\Big]+\sum_{1\le i<j\le N}\frac{1}{|r_i-r_j|}
$$

on antisymmetric $L^2((\mathbb{R}^3\times\{\uparrow,\downarrow\})^N)$, where $v$ is a nuclear Coulomb potential and $s_i$ the spin operators (the Zeeman term may be omitted without changing the result). Let $\varphi_1,\dots,\varphi_n\in H^1(\mathbb{R}^3)$ be atomic orbitals centered at $R_1,\dots,R_n$ with $|r|\varphi_\mu\in L^2$, and define London orbitals

$$
\omega_\mu^{O}(r)=e^{-iA_O(R_\mu)\cdot r}\,\varphi_\mu(r),\qquad \mu=1,\dots,n,
$$

assumed linearly independent. Let $\mathcal{W}_O$ be the span of all $N$-electron Slater determinants built from spin orbitals $\omega_\mu^O\otimes\chi$, $\chi\in\{\uparrow,\downarrow\}$, and let $\mathcal{S}_O\subset\mathcal{W}_O$ be the set of single determinants of orthonormal spin orbitals in that span.

**Theorem.** For any two gauge origins $O,O'$ there is a unitary multiplication operator $U$ with $U\mathcal{W}_O=\mathcal{W}_{O'}$, $U\mathcal{S}_O=\mathcal{S}_{O'}$ and $\langle U\Psi,H(A_{O'})U\Psi\rangle=\langle\Psi,H(A_O)\Psi\rangle$. Consequently the Ritz eigenvalues of $H(A_O)$ on $\mathcal{W}_O$ (full configuration interaction) and the Hartree-Fock energy $\inf_{\Psi\in\mathcal{S}_O,\|\Psi\|=1}\langle\Psi,H(A_O)\Psi\rangle$ do not depend on $O$, and neither do their derivatives with respect to $\mathbf{B}$.

## Context

Magnetic properties such as NMR shieldings and magnetizabilities are second derivatives of the energy with respect to fields; with ordinary finite basis sets they depend spuriously on the arbitrary gauge origin. London orbitals remove this dependence exactly for every basis, which is why gauge-including atomic orbitals are standard in computational NMR.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $A_{O'}-A_O=\frac12\mathbf{B}\times(O-O')$ is constant, it equals $\nabla\chi$ with $\chi(r)=\frac12(\mathbf{B}\times(O-O'))\cdot r$, and gauge covariance gives $H(A_O+\nabla\chi)=UH(A_O)U^{*}$ with $U=\prod_ie^{-i\chi(r_i)}$, because $(p+A+\nabla\chi)e^{-i\chi}f=e^{-i\chi}(p+A)f$. The key identity is $A_{O'}(R_\mu)\cdot r=A_O(R_\mu)\cdot r+\chi(r)$ for every $\mu$, so $\omega_\mu^{O'}=e^{-i\chi}\omega_\mu^O$ with a phase independent of $\mu$; hence $U$ maps determinants to determinants and $\mathcal{W}_O$ onto $\mathcal{W}_{O'}$, preserving orthonormality. Equality of Rayleigh quotients then transfers every variational quantity. Prerequisites are gauge covariance of magnetic Schrodinger operators as quadratic forms, the fact that multiplication by a common one-electron phase maps Slater determinants to Slater determinants, and invariance of Ritz values under unitary equivalence of the trial space.

## Sources

- [F. London, Theorie quantique des courants interatomiques dans les combinaisons aromatiques, J. Phys. Radium 8 (1937) 397-409](https://doi.org/10.1051/jphysrad:01937008010039700)
- [R. Ditchfield, Self-consistent perturbation theory of diamagnetism I. A gauge-invariant LCAO method for NMR chemical shifts, Mol. Phys. 27 (1974) 789-807](https://doi.org/10.1080/00268977400100711)
