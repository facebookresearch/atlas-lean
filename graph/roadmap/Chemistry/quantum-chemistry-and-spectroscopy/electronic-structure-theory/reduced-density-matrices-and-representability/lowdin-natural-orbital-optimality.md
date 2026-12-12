# Lowdin Natural-Orbital Optimality Theorem

Among all r-dimensional orbital subspaces, the span of the r natural orbitals with largest occupation numbers maximizes the expected number of electrons in the subspace, and the maximum equals the sum of the r largest occupation numbers.

Let $\mathfrak{h}$ be a separable complex Hilbert space and let $\gamma$ be a positive trace-class operator on $\mathfrak{h}$; the main example is the one-particle reduced density matrix of an $N$-electron state $\Psi \in \bigwedge^N \mathfrak{h}$, for which $0 \le \gamma \le 1$ and $\mathrm{Tr}\, \gamma = N$. Let $r \ge 1$ be an integer with $r < \dim \mathfrak{h}$. Let $n_1 \ge n_2 \ge \dots \ge n_{r+1} \ge 0$ be the $r+1$ largest eigenvalues of $\gamma$ counted with multiplicity, padded with zeros when $\gamma$ has fewer than $r+1$ positive eigenvalues, and choose orthonormal vectors $\phi_1, \dots, \phi_r$ with $\gamma \phi_k = n_k \phi_k$ (natural orbitals). For a closed subspace $S$ let $P_S$ be the orthogonal projection onto it. Then:

(a) for every subspace $S \subseteq \mathfrak{h}$ with $\dim S = r$,

$$
\mathrm{Tr}(P_S \gamma) \le \sum_{k=1}^{r} n_k,
$$

with equality for $S = \mathrm{span}\lbrace \phi_1, \dots, \phi_r \rbrace$;

(b) if $n_r > n_{r+1}$, equality in (a) holds only for $S = \mathrm{span}\lbrace \phi_1, \dots, \phi_r \rbrace$, which is then the spectral subspace of $\gamma$ for its $r$ largest eigenvalues;

(c) if $\gamma$ is the one-particle reduced density matrix of $\Psi$, then $\mathrm{Tr}(P_S \gamma) = \langle \Psi, \mathrm{d}\Gamma(P_S) \Psi \rangle$ is the expected number of electrons in $S$, where $\mathrm{d}\Gamma(P_S)$ is the second quantization of $P_S$.

## Context

Lowdin introduced natural spin-orbitals as eigenfunctions of the one-particle density matrix and showed that they give the most rapidly convergent orbital basis in this occupation sense. The result is the rigorous basis for natural-orbital truncation of configuration-interaction expansions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) is the Ky Fan maximum principle for compact positive operators: $\sup \lbrace \mathrm{Tr}(P_S \gamma) : \dim S = r \rbrace = \sum_{k \le r} n_k$, attained at the top spectral subspace. One proof expands an orthonormal basis of $S$ in an eigenbasis of $\gamma$, notes that the resulting weights form a doubly substochastic array with row sums at most one and total $r$, and maximizes the linear objective; strictness under $n_r > n_{r+1}$ follows from the same weights. Part (c) follows from the definition of $\gamma$ by $\langle \phi, \gamma \chi \rangle = \langle \Psi, a^{\dagger}(\chi) a(\phi) \Psi \rangle$. Prerequisites are the spectral theorem for compact self-adjoint operators, trace-class calculus with finite-rank projections, the Ky Fan principle with its equality case, and second quantization of one-body operators.

## Sources

- [P.-O. Lowdin, Quantum theory of many-particle systems I. Physical interpretations by means of density matrices, natural spin-orbitals, and convergence problems in the method of configurational interaction, Phys. Rev. 97 (1955) 1474-1489](https://doi.org/10.1103/PhysRev.97.1474)
