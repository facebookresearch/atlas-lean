# Carlson-Keller Theorem on Complementary Density Matrices

For any pure N-particle state and any $1 \le p \le N-1$, the p-particle and (N-p)-particle reduced density matrices have the same nonzero eigenvalues with the same multiplicities, and their eigenvectors are paired through the state as in a Schmidt decomposition.

Let $\mathfrak{h}$ be a separable complex Hilbert space, let $N \ge 2$ and $1 \le p \le N-1$ be integers, and let $\Psi \in \mathfrak{h}^{\otimes N}$ with $\lVert \Psi \rVert = 1$ (for fermions, $\Psi$ lies in the antisymmetric subspace $\bigwedge^N \mathfrak{h}$). Identify $\mathfrak{h}^{\otimes N} = \mathcal{H}_1 \otimes \mathcal{H}_2$ with $\mathcal{H}_1 = \mathfrak{h}^{\otimes p}$ and $\mathcal{H}_2 = \mathfrak{h}^{\otimes (N-p)}$, and define the trace-one reduced density matrices

$$
\Gamma_p = \mathrm{Tr}_{\mathcal{H}_2} |\Psi\rangle\langle\Psi|, \qquad \Gamma'_{N-p} = \mathrm{Tr}_{\mathcal{H}_1} |\Psi\rangle\langle\Psi|.
$$

Then:

(a) there exist a countable index set $J$, numbers $s_k > 0$ with $\sum_{k \in J} s_k^2 = 1$, and orthonormal families $(\phi_k)_{k \in J}$ in $\mathcal{H}_1$ and $(\chi_k)_{k \in J}$ in $\mathcal{H}_2$ such that

$$
\Psi = \sum_{k \in J} s_k \phi_k \otimes \chi_k, \qquad \Gamma_p = \sum_{k \in J} s_k^2 |\phi_k\rangle\langle\phi_k|, \qquad \Gamma'_{N-p} = \sum_{k \in J} s_k^2 |\chi_k\rangle\langle\chi_k|;
$$

(b) consequently $\Gamma_p$ and $\Gamma'_{N-p}$ are positive trace-class operators with the same nonzero eigenvalues, each of the same finite multiplicity, and for each $k$ the eigenvectors satisfy $\chi_k = s_k^{-1} (\langle \phi_k | \otimes 1) \Psi$, where $\langle \phi_k | \otimes 1$ denotes the partial inner product on the first factor;

(c) if $\Psi$ is antisymmetric, $\Gamma'_{N-p}$ coincides with the trace-one (N-p)-particle reduced density matrix obtained by tracing out any $p$ of the particles, so the conclusion holds for the p- and (N-p)-particle reduced density matrices of a fermionic pure state.

## Context

The Carlson-Keller theorem underlies particle-hole duality arguments for pure-state reduced density matrices; for $p = 1$ it says the one-particle and (N-1)-particle matrices share their natural occupations. It is the Schmidt decomposition of quantum information theory applied to a bipartition of the particles.

## Depends on

None.

## Proof depends on

None.

## Expansion

Associate to $\Psi$ the Hilbert-Schmidt operator $T : \overline{\mathcal{H}_2} \to \mathcal{H}_1$ with $\lVert T \rVert_{HS} = 1$; then $\Gamma_p = T T^{*}$ and $\Gamma'_{N-p}$ is the complex conjugate of $T^{*} T$. The singular value decomposition of compact operators yields the Schmidt form (a), and $T T^{*}$ and $T^{*} T$ have equal nonzero eigenvalues with equal multiplicities. Part (c) uses invariance of $|\Psi\rangle\langle\Psi|$ under conjugation by permutations, which makes partial traces over any $p$ factors agree. Prerequisites are Hilbert-Schmidt operators on separable Hilbert spaces, partial traces, the singular value decomposition of compact operators, and the permutation action on tensor powers.

## Sources

- [B. C. Carlson and J. M. Keller, Eigenvalues of density matrices, Phys. Rev. 121 (1961) 659-661](https://doi.org/10.1103/PhysRev.121.659)
