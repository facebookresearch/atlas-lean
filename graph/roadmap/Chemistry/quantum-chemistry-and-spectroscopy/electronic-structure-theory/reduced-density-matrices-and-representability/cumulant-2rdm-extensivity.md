# Size Extensivity of the 2-RDM Cumulant

The cumulant of the two-particle reduced density matrix, its deviation from the antisymmetrized product of one-particle matrices, is additively separable: for a product of states on disjoint orbital sets it has no cross terms, so its trace is additive and scales linearly with system size.

Let $\mathfrak{h} = \mathfrak{h}_A \oplus \mathfrak{h}_B$ be an orthogonal decomposition of $\mathbb{C}^r$, with orthonormal bases indexed by disjoint sets $I_A$ and $I_B$ whose union is $\lbrace 1, \dots, r \rbrace$, and let $a_1, \dots, a_r$ be the corresponding annihilation operators on the fermionic Fock space. For a normalized $N$-particle state $\Phi$ define

$$
\gamma_{ij} = \langle \Phi, a_i^{\dagger} a_j \Phi \rangle, \qquad D_{ij;kl} = \langle \Phi, a_i^{\dagger} a_j^{\dagger} a_l a_k \Phi \rangle, \qquad \lambda_{ij;kl} = D_{ij;kl} - (\gamma_{ik}\gamma_{jl} - \gamma_{il}\gamma_{jk}),
$$

so $\lambda$ is the two-particle cumulant. Let $N_A, N_B \ge 1$, let $\Psi_A = P_A |0\rangle \in \bigwedge^{N_A} \mathfrak{h}_A$ and $\Psi_B = P_B |0\rangle \in \bigwedge^{N_B} \mathfrak{h}_B$ be normalized, where $P_A$ and $P_B$ are polynomials in the creation operators of $I_A$ and of $I_B$ respectively, and let $\Psi = P_A P_B |0\rangle$ be their fermionic product, an $N$-particle state with $N = N_A + N_B$. Let $\lambda^{A}$ and $\lambda^{B}$ be the cumulants of $\Psi_A$ and $\Psi_B$, indexed by $I_A$ and $I_B$. Then:

(a) $\Psi$ is normalized, and the cumulant $\lambda$ of $\Psi$ satisfies $\lambda_{ij;kl} = 0$ unless $i, j, k, l$ all lie in $I_A$ or all lie in $I_B$;

(b) $\lambda_{ij;kl} = \lambda^{A}_{ij;kl}$ for $i,j,k,l \in I_A$ and $\lambda_{ij;kl} = \lambda^{B}_{ij;kl}$ for $i,j,k,l \in I_B$;

(c) for every normalized $N$-particle state, $\sum_{i,j} \lambda_{ij;ij} = \mathrm{Tr}(\gamma^2) - N$, and for the product state

$$
\sum_{i,j} \lambda_{ij;ij} = \sum_{i,j \in I_A} \lambda^{A}_{ij;ij} + \sum_{i,j \in I_B} \lambda^{B}_{ij;ij},
$$

whereas $\sum_{i,j} D_{ij;ij} = N(N-1)$ is not additive.

## Context

The cumulant, or connected part, of the two-particle matrix isolates genuine two-electron correlation and vanishes for single Slater determinants. Its additive separability is what makes cumulant-based reconstructions and functionals size-extensive, a property the full two-particle matrix lacks.

## Depends on

None.

## Proof depends on

None.

## Expansion

Even monomials in the operators of $I_A$ commute with all operators of $I_B$, which gives the factorization $\langle \Psi, X_A X_B \Psi \rangle = \langle \Psi_A, X_A \Psi_A \rangle \langle \Psi_B, X_B \Psi_B \rangle$ for even monomials $X_A$ and $X_B$ and, with $X_A = P_A^{\dagger} P_A$, normalization of $\Psi$. Since $\Psi$ has definite particle numbers in $\mathfrak{h}_A$ and $\mathfrak{h}_B$, $\gamma$ is block diagonal and $D_{ij;kl}$ vanishes unless $\lbrace i,j \rbrace$ and $\lbrace k,l \rbrace$ contain the same number of indices from $I_A$. In the mixed case $i, k \in I_A$ and $j, l \in I_B$, reordering gives $a_i^{\dagger} a_j^{\dagger} a_l a_k = a_i^{\dagger} a_k a_j^{\dagger} a_l$, so $D_{ij;kl} = \gamma_{ik} \gamma_{jl}$, which equals the product term because $\gamma_{il} = 0$; the other mixed patterns follow by antisymmetry, proving (a) and (b). Part (c) uses $\sum_{i,j} D_{ij;ij} = N(N-1)$ and $\sum_{i,j}(\gamma_{ii}\gamma_{jj} - \gamma_{ij}\gamma_{ji}) = N^2 - \mathrm{Tr}(\gamma^2)$. Prerequisites are the graded tensor structure of fermionic Fock space over an orthogonal sum, particle-number superselection, and the factorization lemma for even operators.

## Sources

- [D. A. Mazziotti, Approximate solution for electron correlation through the use of Schwinger probes, Chem. Phys. Lett. 289 (1998) 419-427](https://doi.org/10.1016/S0009-2614%2898%2900470-2)
- [W. Kutzelnigg and D. Mukherjee, Cumulant expansion of the reduced density matrices, J. Chem. Phys. 110 (1999) 2800-2809](https://doi.org/10.1063/1.478189)
