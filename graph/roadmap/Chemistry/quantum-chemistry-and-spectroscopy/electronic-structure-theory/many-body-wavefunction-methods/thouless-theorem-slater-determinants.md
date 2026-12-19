# Thouless Theorem on Non-Orthogonal Slater Determinants

Every Slater determinant that is not orthogonal to a reference determinant equals a nonzero multiple of the exponential of a unique single-excitation operator applied to the reference.

Let $\mathcal{H}$ be a complex one-particle space of finite dimension $M$ with orthonormal basis $\phi_1,\dots,\phi_M$, let $1 \le N < M$, and let $a_p^\dagger, a_p$ be the fermionic creation and annihilation operators of $\phi_p$ on the fermionic Fock space over $\mathcal{H}$. Indices $i,j$ run over the occupied set $\{1,\dots,N\}$ and $a,b$ over the virtual set $\{N+1,\dots,M\}$. The reference is $\Phi_0 = a_1^\dagger \cdots a_N^\dagger |\mathrm{vac}\rangle$. An $N$-electron Slater determinant is a vector $\Phi = b_1^\dagger \cdots b_N^\dagger |\mathrm{vac}\rangle$ with $b_k^\dagger = \sum_{p=1}^{M} U_{pk} a_p^\dagger$, where $U$ is a complex $M \times N$ matrix of rank $N$. Write $U_{\mathrm{o}}$ for the $N \times N$ block of rows $1,\dots,N$ and $U_{\mathrm{v}}$ for the $(M-N) \times N$ block of rows $N+1,\dots,M$.

**Theorem.** If $\langle \Phi_0 | \Phi \rangle \neq 0$, then $\langle \Phi_0 | \Phi \rangle = \det U_{\mathrm{o}}$, the block $U_{\mathrm{o}}$ is invertible, and

$$
\Phi = \det(U_{\mathrm{o}}) \, \exp\Big( \sum_{a=N+1}^{M} \sum_{i=1}^{N} C_{ai} \, a_a^\dagger a_i \Big) \Phi_0, \qquad C = U_{\mathrm{v}} U_{\mathrm{o}}^{-1}.
$$

The pair consisting of the scalar $\det U_{\mathrm{o}}$ and the $(M-N) \times N$ matrix $C$ is unique: if $\Phi = c \exp(\sum_{a,i} C'_{ai} a_a^\dagger a_i) \Phi_0$ with $c \in \mathbb{C}$ and $C'$ complex, then $c = \det U_{\mathrm{o}}$ and $C' = C$. Conversely, for every complex matrix $C$ the vector $\exp(\sum_{a,i} C_{ai} a_a^\dagger a_i)\Phi_0$ is a Slater determinant with overlap $1$ with $\Phi_0$. Hence $C \mapsto \exp(\sum_{a,i} C_{ai} a_a^\dagger a_i)\Phi_0$ is a bijection from $\mathbb{C}^{(M-N) \times N}$ onto the determinants with $\langle \Phi_0 | \Phi \rangle = 1$.

## Context

This is the standard chart of the Grassmannian of $N$-dimensional subspaces near the occupied space of a reference determinant. It underlies the exponential orbital-rotation parametrization of Hartree-Fock theory, its stability analysis, and the singles part of coupled-cluster theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

The overlap formula follows from $\langle \Phi_0 | b_1^\dagger \cdots b_N^\dagger \mathrm{vac} \rangle = \det(\langle \phi_i | b_k \rangle)$, the Gram-determinant identity for wedge products. Since a determinant depends on $U$ only through its column space up to the factor $\det G$ under $U \mapsto UG$, right multiplication by $U_{\mathrm{o}}^{-1}$ reduces $U$ to the block form with identity on top and $C$ below. The operators $a_a^\dagger a_i$ commute pairwise and the exponential $X = \exp(\sum C_{ai} a_a^\dagger a_i)$ satisfies $X a_j^\dagger X^{-1} = a_j^\dagger + \sum_a C_{aj} a_a^\dagger$ and $X |\mathrm{vac}\rangle = |\mathrm{vac}\rangle$, which gives the displayed formula. Uniqueness follows because the column space of the block matrix determines $C$, and the overlap determines the scalar. A fully rigorous proof needs fermionic Fock space with wedge-product determinants, the Gram-determinant overlap lemma, and the conjugation identity for exponentials of commuting even operators.

## Sources

- [D. J. Thouless, Stability conditions and nuclear rotations in the Hartree-Fock theory, Nucl. Phys. 21 (1960) 225-232](https://doi.org/10.1016/0029-5582%2860%2990048-1)
