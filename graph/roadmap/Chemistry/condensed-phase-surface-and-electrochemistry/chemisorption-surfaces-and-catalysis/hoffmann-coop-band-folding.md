# Hoffmann Crystal Orbital Overlap Population Sum Rule and Band Folding

The crystal orbital overlap populations and net populations of an LCAO crystal sum, at each energy, to twice the density of states, and integrate over occupied levels to the Mulliken partition of the electron count; both are intrinsic to the Hamiltonian and overlap, hence invariant under band folding.

Take a finite periodic crystal (Born–von Kármán cell of $N$ unit cells) with a finite atomic-orbital basis $\chi_i$, $i=(\mu,R)$, where $\mu$ runs over the $m$ orbitals of a cell and $R$ over lattice vectors modulo the periodic box. Let $H$ and $S$ be the $Nm\times Nm$ Hamiltonian and overlap matrices, Hermitian and translation invariant, with $S$ positive definite. Let $c_1,\dots,c_{Nm}$ solve $Hc_n=E_nSc_n$ with $c_n^\dagger Sc_{n'}=\delta_{nn'}$, and define the matrix-valued energy measure and density of states

$$
P(E)=2\sum_{n}c_nc_n^\dagger\,\delta(E-E_n),\qquad \mathrm{DOS}(E)=\sum_n\delta(E-E_n),
$$

the factor 2 counting spin. For orbitals $i\neq j$ the crystal orbital overlap population is $\mathrm{COOP}_{ij}(E)=2\,\mathrm{Re}\big(P_{ij}(E)S_{ji}\big)$, and the net population of orbital $i$ is $\mathrm{NP}_i(E)=P_{ii}(E)S_{ii}$. Positive $\mathrm{COOP}_{ij}$ marks energies at which the $ij$ interaction is bonding, negative ones antibonding.

**(i) Sum rule.** As measures in $E$,

$$
\sum_i\mathrm{NP}_i(E)+\sum_{i<j}\mathrm{COOP}_{ij}(E)=2\,\mathrm{DOS}(E).
$$

**(ii) Mulliken partition.** For a Fermi level $E_F$ not equal to any $E_n$, integrating over $E<E_F$ gives $N_e=\sum_i n_i+\sum_{i<j}n_{ij}$, where $N_e=2\,\#\{n:E_n<E_F\}$, $n_i=\int_{E<E_F}\mathrm{NP}_i$ and $n_{ij}=\int_{E<E_F}\mathrm{COOP}_{ij}$ is the Mulliken overlap population of the pair.

**(iii) Intrinsic definition.** For each eigenvalue $\lambda$, the matrix $\sum_{n:E_n=\lambda}c_nc_n^\dagger$ equals $\Pi_\lambda S^{-1}$, where $\Pi_\lambda$ is the spectral projector of $S^{-1}H$ for $\lambda$. Hence $P$, $\mathrm{DOS}$, $\mathrm{NP}_i$ and $\mathrm{COOP}_{ij}$ depend only on $(H,S)$, not on the choice of eigenvectors within degenerate levels or on any labeling by band index and wavevector.

**(iv) Band folding.** Describing the same crystal with a supercell of $p$ primitive cells relabels the basis by a permutation of indices. Under this relabeling $H$, $S$, $P$, $\mathrm{DOS}$ and each $\mathrm{COOP}_{ij}$ are unchanged, although the bands $E_n(k)$ over the smaller Brillouin zone are the folded union of the primitive bands $E_n(k+G)$. In particular, whether a given energy is bonding or antibonding for a given bond does not depend on the choice of cell.

## Context

COOP curves are the extended-system analogue of molecular overlap populations, letting one read off which filled or empty crystal orbitals strengthen or weaken a surface–adsorbate or metal–metal bond. Band-folding invariance guarantees that such bonding arguments do not depend on the unit cell used to draw the bands.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), $\sum_{i,j}P_{ij}S_{ji}=\mathrm{tr}(PS)=2\sum_nc_n^\dagger Sc_n\,\delta(E-E_n)=2\,\mathrm{DOS}$, and pairing the $(i,j)$ and $(j,i)$ terms uses Hermiticity, $P_{ji}S_{ij}=\overline{P_{ij}S_{ji}}$. Part (ii) integrates (i). For (iii), the $S$-orthonormal eigenvectors for $\lambda$ form a basis $C_\lambda$ of $\ker(S^{-1}H-\lambda)$ with $C_\lambda^\dagger SC_\lambda=I$, and $C_\lambda C_\lambda^\dagger S$ is the $S$-orthogonal projector onto that kernel, which is $\Pi_\lambda$ because $S^{-1}H$ is $S$-self-adjoint. Part (iv) follows since conjugating $(H,S)$ by a permutation matrix conjugates $P$ the same way, and Bloch's theorem identifies folded bands with the union of primitive bands at the $p$ wavevectors $k+G$ mapping to each supercell wavevector. The prerequisites are the generalized Hermitian eigenproblem with positive definite metric, spectral projectors, and Bloch decomposition of translation-invariant matrices on a finite torus.

## Sources

- [T. Hughbanks, R. Hoffmann, Chains of trans-edge-sharing molybdenum octahedra: metal-metal bonding in extended systems, J. Am. Chem. Soc. 105 (1983) 3528–3537](https://doi.org/10.1021/ja00349a027)
- [R. Hoffmann, A chemical and theoretical way to look at bonding on surfaces, Rev. Mod. Phys. 60 (1988) 601–628](https://doi.org/10.1103/RevModPhys.60.601)
