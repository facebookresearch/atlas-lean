# Rosina Theorem on Ground-State 2-RDMs

For a Hamiltonian with at most two-body interactions and a nondegenerate ground state, the ground-state two-particle reduced density matrix determines the full N-particle state: the ground state is the only N-particle density operator with that two-particle matrix.

Let $r \ge N \ge 2$ be integers and let $a_1, \dots, a_r$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^r$ obeying the canonical anticommutation relations. For a density operator $\Gamma$ on $\bigwedge^N \mathbb{C}^r$ let $D(\Gamma)_{ij;kl} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j^{\dagger} a_l a_k)$. Let $h$ be a Hermitian $r \times r$ matrix, let $v_{ijkl}$ be complex numbers with $v_{klij} = \overline{v_{ijkl}}$, and let

$$
H = \sum_{i,j} h_{ij} a_i^{\dagger} a_j + \frac{1}{2} \sum_{i,j,k,l} v_{ijkl} a_i^{\dagger} a_j^{\dagger} a_l a_k \quad \text{on } \bigwedge\nolimits^N \mathbb{C}^r.
$$

Assume that the smallest eigenvalue $E_0$ of $H$ is simple, with normalized eigenvector $\Psi_0$, and put $D_0 = D(|\Psi_0\rangle\langle\Psi_0|)$. Then for every density operator $\Gamma$ on $\bigwedge^N \mathbb{C}^r$,

$$
D(\Gamma) = D_0 \implies \Gamma = |\Psi_0\rangle\langle\Psi_0|.
$$

In particular $D_0$ determines $\Psi_0$ up to a phase, and hence all ground-state expectation values, without reference to $H$.

## Context

Rosina's theorem is the reduced-density-matrix analogue of the Hohenberg-Kohn theorem: for two-body Hamiltonians nothing is lost by passing from the ground-state wavefunction to its two-particle matrix. It justifies treating the two-particle matrix as the fundamental variable in variational and contracted-equation methods.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $\gamma_{ij} = \frac{1}{N-1} \sum_m D_{im;jm}$, the energy of any density operator is the linear functional $\mathrm{Tr}(H \Gamma) = \sum h_{ij} \gamma_{ij} + \frac{1}{2} \sum v_{ijkl} D(\Gamma)_{ij;kl}$ of its two-particle matrix. Hence $D(\Gamma) = D_0$ gives $\mathrm{Tr}(H\Gamma) = E_0$. Writing $\Gamma = \sum_k w_k |\Phi_k\rangle\langle\Phi_k|$ with $w_k > 0$, $\sum w_k = 1$, the variational principle gives $\langle \Phi_k, H \Phi_k \rangle \ge E_0$ with equality only if $\Phi_k$ lies in the ground eigenspace, which is one-dimensional, so every $\Phi_k$ is a multiple of $\Psi_0$ and $\Gamma = |\Psi_0\rangle\langle\Psi_0|$. Prerequisites are the CAR algebra and the contraction identity, the spectral decomposition of density operators, and the Rayleigh-Ritz characterization of the smallest eigenvalue with its equality case.

## Sources

- [A. J. Coleman and V. I. Yukalov, Reduced Density Matrices: Coulson's Challenge, Lecture Notes in Chemistry 72, Springer (2000), Ch. 7](https://doi.org/10.1007/978-3-642-58304-9)
- [D. A. Mazziotti (ed.), Reduced-Density-Matrix Mechanics, Adv. Chem. Phys. 134, Wiley (2007), Ch. 1](https://doi.org/10.1002/9780470106600)
