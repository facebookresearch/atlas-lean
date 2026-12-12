# Phillips-Kleinman Cancellation Theorem

Adding the nonlocal operator $\sum_c(E-E_c)|c\rangle\langle c|$ to a Hamiltonian with core eigenstates $|c\rangle$ yields a pseudo-Hamiltonian whose eigenvalue $E$ is shared with the valence state, with pseudo-wavefunctions equal to the valence state plus arbitrary core admixtures.

Let $H$ be a self-adjoint operator on a complex Hilbert space $\mathcal{H}$ with domain $D(H)$, and let $|c\rangle\in D(H)$, $c=1,\dots,n$, be orthonormal eigenvectors with $H|c\rangle=E_c|c\rangle$ (the core states). Let $P=\sum_c|c\rangle\langle c|$ and, for a real number $E$, define the Phillips-Kleinman operator

$$
H_{\mathrm{PK}}(E)=H+\sum_{c=1}^{n}(E-E_c)\,|c\rangle\langle c| ,
$$

self-adjoint on $D(H)$. Then $H_{\mathrm{PK}}(E)=(1-P)H(1-P)+EP$, and for every $\phi\in D(H)$ the following are equivalent:

$$
H_{\mathrm{PK}}(E)\,\phi=E\,\phi\quad\Longleftrightarrow\quad H\,(1-P)\phi=E\,(1-P)\phi .
$$

Consequently: if $\psi\in D(H)$ is a valence eigenvector, $H\psi=E\psi$ with $P\psi=0$, then every pseudo-wavefunction $\phi=\psi+\sum_ca_c|c\rangle$ with arbitrary $a_c\in\mathbb{C}$ satisfies $H_{\mathrm{PK}}(E)\phi=E\phi$; conversely, if $H_{\mathrm{PK}}(E)\phi=E\phi$ and $(1-P)\phi\ne0$, then $\psi=(1-P)\phi$ is an eigenvector of $H$ with eigenvalue $E$ orthogonal to the core. If $E\ge E_c$ for all $c$, the added operator is positive semidefinite, that is, repulsive.

## Context

The repulsive core projector compensates the strong attraction of the nucleus near the core, which is why valence electrons can be described by weak, smooth pseudopotentials. It is the starting point of pseudopotential theory in solids and molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $H|c\rangle=E_c|c\rangle$ and $H$ is self-adjoint, $H$ commutes with the finite-rank projector $P$, so $H=(1-P)H(1-P)+\sum_cE_c|c\rangle\langle c|$ and adding $\sum_c(E-E_c)|c\rangle\langle c|$ replaces the core block by $EP$. The eigen-equation then splits into a core component, which holds identically, and a valence component equal to $H(1-P)\phi=E(1-P)\phi$. Positivity of the added term is immediate from $E-E_c\ge0$. Prerequisites are invariance of eigenspaces of self-adjoint operators, commutation of $H$ with spectral projectors onto finitely many eigenvectors, and the self-adjointness of bounded finite-rank perturbations; the energy dependence of $H_{\mathrm{PK}}(E)$ must be kept explicit.

## Sources

- J. C. Phillips and L. Kleinman, New method for calculating wave functions in crystals and molecules, Phys. Rev. 116 (1959) 287-294. [doi:10.1103/PhysRev.116.287](https://doi.org/10.1103/PhysRev.116.287)
