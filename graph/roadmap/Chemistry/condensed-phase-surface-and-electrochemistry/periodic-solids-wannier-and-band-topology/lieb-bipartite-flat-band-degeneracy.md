# Lieb Flat-Band Degeneracy Theorem for Bipartite Lattices

A chiral tight-binding Hamiltonian on a bipartite graph has zero as an eigenvalue of multiplicity at least the sublattice imbalance, with eigenvectors living on the majority sublattice; periodic lattices with unequal sublattices per cell therefore carry exactly flat bands at zero energy.

Let $A$ and $B$ be disjoint finite sets with $\lvert A \rvert = p$ and $\lvert B \rvert = q$, and let $H$ be a Hermitian operator on $\mathbb{C}^{A \cup B}$ whose matrix elements vanish between two sites of $A$ and between two sites of $B$ (no on-site energies and hopping only between the sublattices). Equivalently, there is a matrix $T \in \mathbb{C}^{p \times q}$ such that, for $x \in \mathbb{C}^A$ and $y \in \mathbb{C}^B$,

$$
H(x, y) = (Ty,\ T^{\dagger}x).
$$

1. (Finite graphs.) $\dim\ker H \ge \lvert p - q \rvert$. If $p \ge q$, then $\ker H \supseteq \{(x, 0) : x \in \ker T^{\dagger}\}$ and $\dim\ker T^{\dagger} \ge p - q$, so there are at least $p - q$ linearly independent zero-energy eigenvectors supported on the majority sublattice $A$. Moreover the spectrum of $H$ is symmetric about $0$: its eigenvalues are $\pm s_1, \dots, \pm s_{\min(p,q)}$, with $s_i \ge 0$ the singular values of $T$, together with $\lvert p - q\rvert$ additional zeros.

2. (Periodic lattices.) Let a $\mathbb{Z}^d$-periodic bipartite tight-binding Hamiltonian have $n_A$ sites of $A$ and $n_B$ sites of $B$ in each unit cell, with $n_A > n_B$, finite-range hopping only between the sublattices, and zero on-site energies. Its Bloch Hamiltonians have the same form, $H(k)(x,y) = (T(k)y,\ T(k)^{\dagger}x)$, with $T(k) \in \mathbb{C}^{n_A \times n_B}$ continuous in $k$. If $E_1(k) \le \dots \le E_{n_A + n_B}(k)$ are the ordered eigenvalues of $H(k)$, then

$$
E_j(k) = 0 \quad \text{for all } k \text{ and all } n_B < j \le n_A,
$$

so the lattice has $n_A - n_B$ exactly flat bands at $E = 0$. For the Lieb (CuO$_2$-type) lattice, $n_A = 2$ and $n_B = 1$.

## Context

Flat bands arising from sublattice imbalance are a central mechanism for ferromagnetism, enhanced correlation effects and unconventional superconductivity in lattice materials and in conjugated molecules. In Lieb's work the same imbalance $\lvert p - q\rvert$ fixes the ground-state spin $\lvert p - q\rvert/2$ of the half-filled repulsive Hubbard model.

## Depends on

None.

## Proof depends on

None.

## Expansion

The finite statement is rank-nullity: $\operatorname{rank} T^{\dagger} \le q$, so $\dim\ker T^{\dagger} \ge p - q$, and $(x,0)$ with $T^{\dagger}x = 0$ satisfies $H(x,0) = (0, T^{\dagger}x) = 0$. The spectral symmetry follows from the singular value decomposition $T = U\Sigma W^{\dagger}$, which block-diagonalizes $H$ into $2 \times 2$ blocks with zero diagonal and off-diagonal entries $s_i$, plus zero blocks, or alternatively from the chiral operator $\Gamma(x,y) = (x,-y)$ anticommuting with $H$. The periodic statement applies the finite one to each $H(k)$ and then orders the eigenvalues $-s_{n_B}(k) \le \dots \le -s_1(k) \le 0 = \dots = 0 \le s_1(k) \le \dots \le s_{n_B}(k)$, using Bloch's decomposition for periodic tight-binding operators. All ingredients are finite-dimensional linear algebra plus the discrete Bloch transform on $\ell^2(\mathbb{Z}^d;\mathbb{C}^{n_A+n_B})$.

## Sources

- [B. Sutherland, Localization of electronic wave functions due to local topology, Phys. Rev. B 34 (1986) 5208–5211](https://doi.org/10.1103/PhysRevB.34.5208)
- [E. H. Lieb, Two theorems on the Hubbard model, Phys. Rev. Lett. 62 (1989) 1201–1204](https://doi.org/10.1103/PhysRevLett.62.1201)
