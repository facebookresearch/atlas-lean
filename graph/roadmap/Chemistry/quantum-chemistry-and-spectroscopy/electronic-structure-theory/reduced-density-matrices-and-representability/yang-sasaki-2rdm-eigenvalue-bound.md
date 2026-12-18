# Yang-Sasaki Bound on Two-Fermion Density Matrix Eigenvalues

For N fermions in M orbitals, with the two-particle reduced density matrix normalized to trace $N(N-1)$, its largest eigenvalue is at most $N(M-N+2)/M$, so it grows at most linearly in $N$.

Let $M \ge N \ge 2$ be integers and let $a_1, \dots, a_M$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^M$ obeying the canonical anticommutation relations. For a density operator $\Gamma$ (Hermitian, positive semidefinite, trace one) on $\bigwedge^N \mathbb{C}^M$ let $D$ be the $M^2 \times M^2$ matrix with entries

$$
D_{ij;kl} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j^{\dagger} a_l a_k), \qquad 1 \le i,j,k,l \le M,
$$

row index $(i,j)$ and column index $(k,l)$. Then $D$ is Hermitian and positive semidefinite with $\mathrm{Tr}\, D = N(N-1)$, and its largest eigenvalue satisfies

$$
\lambda_{\max}(D) \le \frac{N(M-N+2)}{M}.
$$

Equivalently, for every pair-annihilation operator $B = \sum_{k,l} w_{kl} a_l a_k$ with $w_{kl} = -w_{lk}$ and $\sum_{k,l} |w_{kl}|^2 = 1$, one has $\mathrm{Tr}(\Gamma B^{\dagger} B) \le N(M-N+2)/M$.

## Context

Yang introduced off-diagonal long-range order and showed that a macroscopic pair eigenvalue of the two-particle matrix signals pair condensation, while Fermi statistics caps this eigenvalue at order $N$, in contrast with order $N^2$ for bosons. Sasaki analyzed eigenvalue bounds for fermion density matrices of all orders; the bound is attained for even $N$ by antisymmetrized geminal powers.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $D_{ij;kl} = \mathrm{Tr}(\Gamma (a_j a_i)^{\dagger} (a_l a_k))$ is a Gram matrix antisymmetric in each index pair, its largest eigenvalue is the maximum of $\mathrm{Tr}(\Gamma B^{\dagger} B)$ over normalized antisymmetric $w$, and by convexity it suffices to bound $\langle \Psi, B^{\dagger} B \Psi \rangle$ for pure states. Using unitary invariance, bring the antisymmetric matrix $w$ to its canonical block form with pair amplitudes $g_1, \dots, g_{\lfloor M/2 \rfloor}$ on orbital pairs, so that $B$ becomes a weighted sum of commuting pair annihilators $b_p = a_{2p} a_{2p-1}$. The remaining step bounds the largest eigenvalue of $B^{\dagger} B$ on the $N$-particle sector, via the quasi-spin algebra spanned by $\sum_p \overline{g_p} b_p^{\dagger}$ and its adjoint and an extremal argument showing that equal amplitudes are worst. Prerequisites are the canonical form of complex antisymmetric matrices under unitary congruence, the CAR algebra with pair operators, the variational characterization of the largest eigenvalue, and the quasi-spin eigenvalue estimate.

## Sources

- [C. N. Yang, Concept of off-diagonal long-range order and the quantum phases of liquid He and of superconductors, Rev. Mod. Phys. 34 (1962) 694-704](https://doi.org/10.1103/RevModPhys.34.694)
- [F. Sasaki, Eigenvalues of fermion density matrices, Phys. Rev. 138 (1965) B1338-B1342](https://doi.org/10.1103/PhysRev.138.B1338)
