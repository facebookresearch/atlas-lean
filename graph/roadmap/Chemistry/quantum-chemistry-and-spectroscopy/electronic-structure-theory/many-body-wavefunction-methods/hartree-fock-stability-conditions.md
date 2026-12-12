# Thouless-Cizek-Paldus Stability Conditions for Hartree-Fock

At a Hartree-Fock stationary determinant, positive semidefiniteness of the orbital Hessian built from the stability matrices is necessary for a local energy minimum among determinants, and positive definiteness is sufficient.

Let the one-particle space have finite dimension $M$ with orthonormal spin orbitals, occupied indices $i,j \in \{1,\dots,N\}$ and virtual indices $a,b \in \{N+1,\dots,M\}$, $1 \le N < M$, and let $H$ be a Hermitian Hamiltonian with at most two-body terms and antisymmetrized integrals $\langle pq \| rs \rangle$. Let $\Phi_0$ be the determinant occupying orbitals $1,\dots,N$ with energy $E_0 = \langle \Phi_0 | H | \Phi_0 \rangle$, and assume it is stationary, that is Brillouin's condition $\langle \Phi_i^a | H | \Phi_0 \rangle = 0$ holds for all $i, a$, where $\Phi_i^a = a_a^\dagger a_i \Phi_0$ and $\Phi_{ij}^{ab} = a_a^\dagger a_b^\dagger a_j a_i \Phi_0$. Define the $N(M-N) \times N(M-N)$ matrices

$$
A_{ai,bj} = \langle \Phi_i^a | H - E_0 | \Phi_j^b \rangle, \qquad B_{ai,bj} = \langle ab \| ij \rangle ,
$$

so $A$ is Hermitian and $B$ is complex symmetric, and the stability matrix $\mathbf{H} = \begin{pmatrix} A & B \\ \bar{B} & \bar{A} \end{pmatrix}$. For $C \in \mathbb{C}^{(M-N) \times N}$ let $\Phi(C) = \exp(\sum_{a,i} C_{ai} a_a^\dagger a_i)\Phi_0$ and $\mathcal{E}(C) = \langle \Phi(C) | H | \Phi(C) \rangle / \langle \Phi(C) | \Phi(C) \rangle$.

**Theorem.** With $c$ the vector of entries $C_{ai}$,

$$
\mathcal{E}(C) = E_0 + \frac{1}{2} \begin{pmatrix} c \\ \bar{c} \end{pmatrix}^{\dagger} \mathbf{H} \begin{pmatrix} c \\ \bar{c} \end{pmatrix} + O(|c|^3) .
$$

Consequently: (i) if $\Phi_0$ is a local minimum of the energy on the manifold of $N$-electron determinants, then $\mathbf{H}$ is positive semidefinite; (ii) if $\mathbf{H}$ is positive definite, then $\mathcal{E}(C) > E_0$ for all sufficiently small $C \neq 0$, so $\Phi_0$ is a strict local minimum up to normalization. (iii) If all orbitals and integrals are real, then $A$ and $B$ are real symmetric and, writing $c = x + iy$ with real $x, y$, the quadratic term equals $x^{\mathsf{T}}(A + B)x + y^{\mathsf{T}}(A - B)y$. Hence stability under real orbital variations is governed by $A + B$, stability of a real solution under complex variations additionally by $A - B$, and a negative eigenvalue of either matrix exhibits a lower-energy determinant arbitrarily close to $\Phi_0$.

## Context

Stability analysis detects whether a converged Hartree-Fock solution is a true minimum or a saddle point, and reveals symmetry breaking such as restricted-to-unrestricted instabilities. For closed-shell spin-restricted references, Cizek and Paldus decompose $A$ and $B$ into singlet and triplet spin-adapted blocks, and a negative eigenvalue of the triplet block signals spin-symmetry breaking.

## Depends on

- [Thouless Theorem on Non-Orthogonal Slater Determinants](thouless-theorem-slater-determinants.md)

## Proof depends on

- [Thouless Theorem on Non-Orthogonal Slater Determinants](thouless-theorem-slater-determinants.md)

## Expansion

By the Thouless theorem, $C \mapsto \Phi(C)$ is a chart of the determinant manifold near $\Phi_0$, modulo normalization, so local minimality of the energy there is local minimality of $\mathcal{E}$ at $C = 0$. Expanding $\Phi(C) = (1 + T_1 + T_1^2 / 2)\Phi_0 + O(|c|^3)$, the norm is $1 + c^\dagger c + O(|c|^4)$, the linear term vanishes by Brillouin's condition, and the quadratic terms are $c^\dagger A c$ from singles-singles matrix elements and $\mathrm{Re}(c^{\mathsf{T}} \bar{B} c)$ from $\langle \Phi_0 | H | \Phi_{ij}^{ab} \rangle = \langle ij \| ab \rangle$ using antisymmetry. Parts (i) and (ii) follow from the second-order necessary and sufficient conditions for a smooth function of the real variables $(\mathrm{Re}\, c, \mathrm{Im}\, c)$, and (iii) is a direct expansion. A fully rigorous proof needs the Thouless chart, Slater-Condon matrix elements for singles and doubles, and second-order optimality conditions in finite dimensions.

## Sources

- [D. J. Thouless, Stability conditions and nuclear rotations in the Hartree-Fock theory, Nucl. Phys. 21 (1960) 225-232](https://doi.org/10.1016/0029-5582%2860%2990048-1)
- [J. Cizek and J. Paldus, Stability conditions for the solutions of the Hartree-Fock equations for atomic and molecular systems, J. Chem. Phys. 47 (1967) 3976-3985](https://doi.org/10.1063/1.1701562)
