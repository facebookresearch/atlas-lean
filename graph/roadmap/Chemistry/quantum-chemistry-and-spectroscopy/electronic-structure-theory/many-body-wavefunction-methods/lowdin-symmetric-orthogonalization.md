# Optimality of Lowdin Symmetric Orthogonalization

Symmetric orthogonalization by the inverse square root of the overlap matrix produces the unique orthonormal family closest, in total squared distance, to a given linearly independent family.

Let $\mathcal{H}$ be a complex Hilbert space and $\chi_1,\dots,\chi_n \in \mathcal{H}$ linearly independent, with overlap matrix $S_{kl} = \langle \chi_k | \chi_l \rangle$, which is Hermitian positive definite. Let $S^{-1/2}$ be the unique Hermitian positive-definite inverse square root of $S$, and define

$$
\varphi_l = \sum_{k=1}^{n} \chi_k \, (S^{-1/2})_{kl} \qquad (l = 1,\dots,n).
$$

**Theorem.** The family $\varphi_1,\dots,\varphi_n$ is orthonormal and spans the same subspace as $\chi_1,\dots,\chi_n$. For every orthonormal family $\psi_1,\dots,\psi_n$ in $\mathcal{H}$,

$$
\sum_{k=1}^{n} \| \psi_k - \chi_k \|^2 \;\ge\; \sum_{k=1}^{n} \| \varphi_k - \chi_k \|^2 \;=\; \sum_{j=1}^{n} \big( \sqrt{s_j} - 1 \big)^2,
$$

where $s_1,\dots,s_n > 0$ are the eigenvalues of $S$, and equality holds if and only if $\psi_k = \varphi_k$ for every $k$.

## Context

Symmetric orthogonalization is the standard way to build orthonormal atomic-like orbitals in quantum chemistry, underpinning Lowdin population analysis and orthogonalized basis sets. The least-squares characterization, due to Carlson and Keller, explains why these orbitals stay as close as possible to the original atomic functions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Orthonormality is the computation $\langle \varphi_k | \varphi_l \rangle = (S^{-1/2} S S^{-1/2})_{kl} = \delta_{kl}$. Expanding the squares, $\sum \|\psi_k - \chi_k\|^2 = n + \mathrm{Tr}\, S - 2\,\mathrm{Re} \sum_k \langle \psi_k | \chi_k \rangle$, so one must maximize $\mathrm{Re} \sum_k \langle \psi_k | \chi_k \rangle = \mathrm{Re}\,\mathrm{Tr}(K S^{1/2})$ with $K_{kl} = \langle \psi_k | \varphi_l \rangle$ a contraction matrix. In an eigenbasis $u_j$ of $S^{1/2}$ this equals $\sum_j \sqrt{s_j}\, \mathrm{Re} \langle u_j | K u_j \rangle \le \sum_j \sqrt{s_j}$, with equality only if $K u_j = u_j$ for all $j$, that is $K = I$, which forces $\psi_k = \varphi_k$. A fully rigorous proof needs the continuous functional calculus for positive-definite Hermitian matrices (square root and inverse square root), the bound $\mathrm{Re}\langle u | K u \rangle \le 1$ with its equality case for contractions and unit vectors, and finite sums of inner products in a Hilbert space.

## Sources

- [P.-O. Lowdin, On the non-orthogonality problem connected with the use of atomic wave functions, J. Chem. Phys. 18 (1950) 365-375](https://doi.org/10.1063/1.1747632)
- [B. C. Carlson and J. M. Keller, Orthogonalization procedures and the localization of Wannier functions, Phys. Rev. 105 (1957) 102-103](https://doi.org/10.1103/PhysRev.105.102)
