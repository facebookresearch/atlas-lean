# GMRES residual norms of a complex linear system

Let $n \ge 1$, let $A \in \mathbb{C}^{n \times n}$ and $b \in \mathbb{C}^n$, and let $\|v\|_2 = \bigl(\sum_{i=1}^n |v_i|^2\bigr)^{1/2}$ be the Euclidean norm on $\mathbb{C}^n$. For an integer $k \ge 0$, the $k$-th Krylov subspace of $A$ and $b$ is the complex linear span of the first $k$ Krylov vectors,

$$
\mathcal{K}_k(A, b) = \operatorname{span}_{\mathbb{C}}\{b, Ab, \dots, A^{k-1} b\},
$$

with $\mathcal{K}_0(A, b) = \{0\}$. The $k$-th GMRES residual norm of the system $Ax = b$ with initial guess $x_0 = 0$ is

$$
\rho_k(A, b) = \min_{x \in \mathcal{K}_k(A, b)} \|b - Ax\|_2 .
$$

The minimum is attained, since it is the distance from $b$ to the finite-dimensional subspace $A\mathcal{K}_k(A, b)$. A vector $x_k \in \mathcal{K}_k(A, b)$ attaining it is a $k$-th GMRES iterate, and $r_k = b - A x_k$ is its residual, so that $\|r_k\|_2 = \rho_k(A, b)$. For $k = 0$ the only iterate is $x_0 = 0$, so $r_0 = b$ and $\rho_0(A, b) = \|b\|_2$.

These are variational quantities, not the output of an algorithm. They are defined for every $k \ge 0$, also after the Krylov subspaces have stopped growing, from which step on $\rho_k(A, b)$ stays constant. Their definition does not presuppose that one more Arnoldi step can be taken, and it does not make $\rho_k(A, b)$ reach $0$: when $A$ is singular the minimizer $x_k$ need not be unique, and $b$ may lie in no $A\mathcal{K}_k(A, b)$, as for $A = 0$ and $b \ne 0$, where $\rho_k(A, b) = \|b\|_2$ for every $k$. The practical algorithm builds the iterates from an Arnoldi basis and stops at the step at which the Krylov subspaces stop growing.

## Depends on

- [Krylov vectors](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/krylov-vec.md), here of the operator $x \mapsto Ax$ on $\mathbb{C}^n$ with its Euclidean inner product.

## Proof depends on

None; this is a definition.

## Related topics

- [GMRES iterate](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/is-gmresiterate.md): the same minimization for a real matrix and a real right-hand side, with an arbitrary initial guess.
- [Krylov subspace](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/krylov.md): the real Krylov subspaces.
- [The Arnoldi relation](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/arnoldi-relation.md): the orthonormal Krylov basis with which practical GMRES computes its iterates.

## Sources

- Y. Saad and M. H. Schultz, GMRES: a generalized minimal residual algorithm for solving nonsymmetric linear systems, *SIAM J. Sci. Stat. Comput.* 7 (1986), 856–869 (not read; unverified).
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 6.5.1, p. 172 (the GMRES approximation minimizes $\|b - Ax\|_2$ over $x_0 + \mathcal{K}_m$), and Section 6.5.9, p. 193 (the complex case, with the complex inner product of $\mathbb{C}^n$); Section 5.2.1, the remark after the proof of Proposition 5.3, p. 138 (for singular $A$ the minimizer need not be unique); Section 6.5.1, Algorithm 6.9, line 8, p. 172 (the algorithm stops when the Arnoldi process cannot continue). That $\rho_k(A, b)$ stays constant once the Krylov subspaces stop growing, and the example $A = 0$, are derived here. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- P. Matalon and N. Spillane, Any nonincreasing convergence curves are simultaneously possible for GMRES and weighted GMRES, as well as for left and right preconditioned GMRES, *Found. Comput. Math.* 26 (2026), <https://doi.org/10.1007/s10208-026-09768-4> (not read; unverified); arXiv:2506.17193v2, Section 1, equation (1), p. 4, for complex systems with $x_0 = 0$. <https://arxiv.org/abs/2506.17193v2>
