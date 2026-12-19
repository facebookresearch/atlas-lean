# Nesbet Theorem on the Exact Correlation Energy

For an intermediate-normalized eigenfunction of a two-body Hamiltonian, the energy depends only on the reference, single and double excitation coefficients; for a Hartree-Fock reference it is a sum of pair contributions from the doubles.

Let the one-particle space have finite dimension $M$ with orthonormal spin orbitals, occupied indices $i,j,k \in \{1,\dots,N\}$ and virtual indices $a,b \in \{N+1,\dots,M\}$, $1 \le N < M$, and let

$$
H = \sum_{pq} h_{pq} \, a_p^\dagger a_q + \frac{1}{4} \sum_{pqrs} \langle pq \| rs \rangle \, a_p^\dagger a_q^\dagger a_s a_r ,
$$

with $h$ Hermitian and $\langle pq \| rs \rangle = \langle pq | rs \rangle - \langle pq | sr \rangle$ the antisymmetrized two-electron integrals in physicists' notation. Let $\Phi_0 = a_1^\dagger \cdots a_N^\dagger |\mathrm{vac}\rangle$, $E_{\mathrm{ref}} = \langle \Phi_0 | H | \Phi_0 \rangle$, $\Phi_i^a = a_a^\dagger a_i \Phi_0$, $\Phi_{ij}^{ab} = a_a^\dagger a_b^\dagger a_j a_i \Phi_0$, and $f_{ia} = h_{ia} + \sum_{k} \langle ik \| ak \rangle$. Let $\Psi$ be an $N$-electron eigenvector, $H\Psi = E\Psi$, with $\langle \Phi_0 | \Psi \rangle = 1$, expanded as

$$
\Psi = \Phi_0 + \sum_{i,a} c_i^a \Phi_i^a + \sum_{i<j, \, a<b} c_{ij}^{ab} \Phi_{ij}^{ab} + (\text{triple and higher excitations}) .
$$

**Theorem.** The eigenvalue satisfies

$$
E = E_{\mathrm{ref}} + \sum_{i,a} f_{ia} \, c_i^a + \sum_{i<j, \, a<b} \langle ij \| ab \rangle \, c_{ij}^{ab} .
$$

If $\Phi_0$ satisfies Brillouin's condition $f_{ia} = 0$ for all $i,a$, as for a canonical or noncanonical Hartree-Fock determinant, then the correlation energy is the sum of pair energies

$$
E - E_{\mathrm{ref}} = \sum_{i<j} e_{ij}, \qquad e_{ij} = \sum_{a<b} \langle ij \| ab \rangle \, c_{ij}^{ab} .
$$

## Context

Nesbet's theorem shows that electron correlation is governed by pairs: triples and higher excitations influence the energy only indirectly through the singles and doubles coefficients. It is the basis of the projected energy expression of coupled cluster and of pair-correlation and electron-pair approximations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $H$ is Hermitian and $\langle \Phi_0 | \Psi \rangle = 1$, one has $E = E\langle \Phi_0 | \Psi \rangle = \langle \Phi_0 | H \Psi \rangle$. By the Slater-Condon rules for a Hamiltonian with at most two-body terms, $\langle \Phi_0 | H | \Phi_K \rangle = 0$ for every determinant $\Phi_K$ differing from $\Phi_0$ in three or more spin orbitals, while $\langle \Phi_0 | H | \Phi_i^a \rangle = f_{ia}$ and $\langle \Phi_0 | H | \Phi_{ij}^{ab} \rangle = \langle ij \| ab \rangle$ with the stated sign conventions. Substituting the expansion gives the formula, and Brillouin's condition removes the singles. A fully rigorous proof needs the determinant basis of fermionic Fock space, the Slater-Condon rules with signs, and the vanishing of two-body matrix elements beyond double excitations; in coupled-cluster form the doubles coefficients are $c_{ij}^{ab} = t_{ij}^{ab} + t_i^a t_j^b - t_i^b t_j^a$.

## Sources

- [R. K. Nesbet, Brueckner's theory and the method of superposition of configurations, Phys. Rev. 109 (1958) 1632-1638](https://doi.org/10.1103/PhysRev.109.1632)
