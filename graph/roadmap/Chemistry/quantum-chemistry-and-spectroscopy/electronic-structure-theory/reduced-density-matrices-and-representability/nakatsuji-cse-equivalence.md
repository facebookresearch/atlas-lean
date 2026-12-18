# Nakatsuji Contracted Schrodinger Equation Theorem

For a Hamiltonian with at most two-body interactions, an N-fermion state satisfies the Schrodinger equation exactly when it satisfies the equation obtained by contracting it onto two particles, an equation in its 2-, 3- and 4-particle reduced density matrices.

Let $r \ge N \ge 2$ be integers and let $a_1, \dots, a_r$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^r$ obeying the canonical anticommutation relations. Let $h$ be a Hermitian $r \times r$ matrix, let $v_{ijkl}$ be complex numbers with $v_{klij} = \overline{v_{ijkl}}$, and let

$$
H = \sum_{i,j} h_{ij} a_i^{\dagger} a_j + \frac{1}{2} \sum_{i,j,k,l} v_{ijkl} a_i^{\dagger} a_j^{\dagger} a_l a_k
$$

act on $\bigwedge^N \mathbb{C}^r$. Let $\Psi \in \bigwedge^N \mathbb{C}^r$ with $\lVert \Psi \rVert = 1$ and let $E \in \mathbb{R}$. Say that $(\Psi, E)$ satisfies the contracted Schrodinger equation if

$$
\langle \Psi, a_i^{\dagger} a_j^{\dagger} a_l a_k (H - E) \Psi \rangle = 0 \quad \text{for all } 1 \le i,j,k,l \le r.
$$

Then:

(a) by the anticommutation relations, the left-hand side is an explicit linear combination, with coefficients built from $h$, $v$, $E$ and Kronecker deltas, of entries of the 2-, 3- and 4-particle reduced density matrices of $\Psi$, namely $\langle \Psi, a_{i_1}^{\dagger} \cdots a_{i_p}^{\dagger} a_{j_p} \cdots a_{j_1} \Psi \rangle$ for $p \in \lbrace 2, 3, 4 \rbrace$;

(b) $(\Psi, E)$ satisfies the contracted Schrodinger equation if and only if $H \Psi = E \Psi$.

## Context

Nakatsuji's theorem shows that the hierarchy of density equations does not lose information when it is truncated at the two-particle level, provided the higher reduced density matrices come from one and the same N-particle state. It is the foundation of contracted Schrodinger equation methods, in which reconstruction of the 3- and 4-particle matrices from the 2-particle matrix is the central approximation.

## Depends on

None.

## Proof depends on

None.

## Expansion

The direction from $H\Psi = E\Psi$ is immediate. Conversely, on $\bigwedge^N \mathbb{C}^r$ one has $a_i^{\dagger} a_j = \frac{1}{N-1} \sum_m a_i^{\dagger} a_m^{\dagger} a_m a_j$, so $H = \sum K_{ij;kl} a_i^{\dagger} a_j^{\dagger} a_l a_k$ for suitable coefficients, and the contracted equation gives $\langle \Psi, H (H - E) \Psi \rangle = 0$. Contracting with $\sum_{i,j} a_i^{\dagger} a_j^{\dagger} a_j a_i = \hat{N}(\hat{N} - 1)$ gives $N(N-1) \langle \Psi, (H - E) \Psi \rangle = 0$, hence $\lVert (H - E) \Psi \rVert^2 = \langle \Psi, H(H-E)\Psi \rangle - E \langle \Psi, (H-E)\Psi \rangle = 0$. Part (a) is a normal-ordering computation of a product of two quartic monomials. Prerequisites are the CAR algebra on finite Fock space, the rewriting of one-body operators as two-body operators on the N-particle sector, Hermiticity of $H$, and normal ordering of degree-eight products.

## Sources

- [H. Nakatsuji, Equation for the direct determination of the density matrix, Phys. Rev. A 14 (1976) 41-50](https://doi.org/10.1103/PhysRevA.14.41)
