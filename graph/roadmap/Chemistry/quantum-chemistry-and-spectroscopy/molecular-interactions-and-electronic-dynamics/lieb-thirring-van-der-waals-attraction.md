# Rigorous van der Waals attraction between neutral atoms

Two neutral atoms with clamped nuclei attract at large separation $R$: the interaction energy is at most $-c R^{-6}$ (Lieb–Thirring), and for atoms with nondegenerate ground states it equals $-\sigma R^{-6}+O(R^{-7})$ with an explicit $\sigma>0$ (Anapolitanos–Sigal).

Use atomic units. For nuclear charges $Z_A,Z_B\in\mathbb N$ at $0$ and $y\in\mathbb R^3$, let $N=Z_A+Z_B$ and let $H(y)$ be the clamped-nuclei electronic Hamiltonian of the $N$ electrons including the nuclear repulsion $Z_AZ_B/|y|$, acting on the antisymmetric subspace of $L^2((\mathbb R^3\times\{\uparrow,\downarrow\})^N)$; set $E(y)=\inf\sigma(H(y))$. Let $E_A$ and $E_B$ be the ground-state energies (bottoms of the spectra) of the isolated neutral atoms, with $Z_A$ and $Z_B$ electrons respectively, and write $W(y)=E(y)-E_A-E_B$.

1. (Lieb–Thirring.) There are $c>0$ and $R_0<\infty$ such that $W(y)\le-c\,|y|^{-6}$ for all $|y|\ge R_0$.
2. (Anapolitanos–Sigal.) In this part work in the spin-free formulation: the atomic Hamiltonians $H_A,H_B$ and the diatomic Hamiltonian $H(y)$ act on $L^2$ of the electron positions restricted to subspaces of prescribed permutation symmetry, the subspace for $H(y)$ being the one induced from the atomic subspaces, and $E_A,E_B,E(y)$ and $W(y)$ are redefined as the bottoms of the spectra of these restrictions. Assume that $E_A$ and $E_B$ are simple isolated eigenvalues of $H_A$ and $H_B$ on their subspaces, with normalized ground states $\psi_A,\psi_B$. Let $d_A=\sum_{i\in A}x_i$, $d_B=\sum_{j\in B}(x_j-y)$ be the electronic dipole operators, $\hat y=y/|y|$, $f=d_A\cdot d_B-3(d_A\cdot\hat y)(d_B\cdot\hat y)$ and $\Phi=f\,\psi_A\otimes\psi_B$. Then $\Phi\perp\psi_A\otimes\psi_B$, and with

$$\sigma=\Big\langle\Phi,\big(H_A\otimes1+1\otimes H_B-E_A-E_B\big)^{-1}\Phi\Big\rangle>0,$$

independent of $\hat y$, one has, as $|y|\to\infty$,

$$W(y)=-\frac{\sigma}{|y|^{6}}+O\big(|y|^{-7}\big),\qquad \nabla W(y)=\frac{6\sigma\,y}{|y|^{8}}+O\big(|y|^{-8}\big).$$

Here $H_A\otimes1+1\otimes H_B$ acts on the tensor product of the two atomic subspaces, and its resolvent is taken on the orthogonal complement of $\psi_A\otimes\psi_B$ there, where it is bounded by the spectral gap.

## Context

Research level. These results prove the London $R^{-6}$ law of dispersion forces from the many-body Coulomb Schrödinger equation; the attractive force follows from the gradient asymptotics. The atomic dipole moments vanish because a nondegenerate atomic ground state is rotation invariant, so the first-order dipole–dipole term is zero and the leading term is second order. Exchange between the two electron clouds contributes only exponentially small corrections because atomic bound states decay exponentially.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Agmon–Combes–Thomas exponential decay of molecular bound states](combes-thomas-agmon-exponential-decay.md)

## Expansion

Upper bound: use a trial state built from $\psi_A\otimes\psi_B$ plus a small correlated dipole–dipole correction, antisymmetrized; exponential decay makes exchange terms $O(e^{-a|y|})$, the multipole expansion of the inter-atomic Coulomb interaction gives $|y|^{-3}f$ plus $O(|y|^{-4})$, and optimizing the correction lowers the energy by a positive multiple of $|y|^{-6}$. Asymptotics: a Feshbach–Schur reduction onto $\psi_A\otimes\psi_B$, using the gap of $H_A\otimes1+1\otimes H_B$ above $E_A+E_B$ on the complement, the multipole expansion with remainder, and exponential decay of the atomic ground states to control the antisymmetrization; the force is treated by differentiating the reduced equation. Needed: the clamped-nuclei Hamiltonian and HVZ-type spectral facts, exponential decay of atomic eigenfunctions, the multipole expansion of $|x-x'-y|^{-1}$ with remainder, and the Feshbach–Schur map.

## Sources

- Elliott H. Lieb and Walter E. Thirring, *Universal nature of van der Waals forces for Coulomb systems*, Physical Review A 34 (1986) 40–46, <https://doi.org/10.1103/physreva.34.40>.
- Ioannis Anapolitanos and Israel Michael Sigal, *Long-Range Behavior of the van der Waals Force*, Communications on Pure and Applied Mathematics 70 (2017) 1633–1671, <https://doi.org/10.1002/cpa.21695>.
