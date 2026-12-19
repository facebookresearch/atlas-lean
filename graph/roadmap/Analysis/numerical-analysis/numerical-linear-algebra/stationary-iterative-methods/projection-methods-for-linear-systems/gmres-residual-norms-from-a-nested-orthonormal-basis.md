# GMRES residual norms from a nested orthonormal basis of the Krylov residual spaces

Let $A \in \mathbb{C}^{n \times n}$ and $b \in \mathbb{C}^n$, let $\langle u, v \rangle = \sum_{i=1}^n \overline{u_i}\, v_i$ be the Euclidean inner product on $\mathbb{C}^n$, and let $\mathcal{K}_k(A, b)$ and $\rho_k(A, b)$ be the Krylov subspaces and GMRES residual norms with initial guess $x_0 = 0$. Let $m \ge 0$ and let $w_1, \dots, w_m \in \mathbb{C}^n$ be orthonormal vectors such that

$$
A\mathcal{K}_k(A, b) = \operatorname{span}\{w_1, \dots, w_k\} \qquad \text{for every } k = 1, \dots, m .
$$

Then, for every $k = 0, 1, \dots, m$, every $k$-th GMRES iterate has the residual $r_k = b - \sum_{j=1}^{k} \langle w_j, b \rangle\, w_j$, and

$$
\rho_k(A, b)^2 = \|b\|_2^2 - \sum_{j=1}^{k} |\langle w_j, b \rangle|^2 .
$$

In particular $\rho_{k-1}(A, b)^2 - \rho_k(A, b)^2 = |\langle w_k, b \rangle|^2$ for $1 \le k \le m$. The hypothesis forces $\dim A\mathcal{K}_k(A, b) = k$ for $k \le m$; for $m = 0$ it is empty and the statement reduces to $r_0 = b$ and $\rho_0(A, b) = \|b\|_2$.

## Depends on

- [GMRES residual norms of a complex linear system](gmres-residual-norms-of-a-complex-linear-system.md)

## Proof depends on

- [Distance to a subspace as the norm of the projection residual](../../../../hilbert-spaces/derivatives-of-the-norm/inf-dist-eq-norm-sub-star-projection.md), for the value of the minimum: $\rho_k(A, b) = \|b - P_k b\|_2$, where $P_k$ is the orthogonal projector onto $A\mathcal{K}_k(A, b)$.
- [Existence and uniqueness of the nearest point](../../../../hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md), applied to the subspace $A\mathcal{K}_k(A, b)$ of $\mathbb{C}^n$ viewed as a real inner product space (with the same norm), for the residuals: for every $k$-th GMRES iterate $x_k$, the vector $A x_k$ is a point of $A\mathcal{K}_k(A, b)$ nearest to $b$, so $A x_k = P_k b$ and all $k$-th GMRES iterates have the same residual $b - P_k b$.
- [Orthonormal expansion in a finite span](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/eq-sum-inner-smul-of-mem-span.md)

## Sources

- K. Du, J. Duintjer Tebbens and G. Meurant, Any admissible harmonic Ritz value set is possible for GMRES, *Electron. Trans. Numer. Anal.* 47 (2017), 37–56, <https://etna.ricam.oeaw.ac.at/vol.47.2017/pp37-56.dir/pp37-56.pdf>, Section 2, p. 39: for a nonsingular complex $A$, the GMRES residual is the orthogonal projection of $r_0$ onto the orthogonal complement of $A\mathcal{K}_k(A, r_0)$, and so is unique.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 5.2.1, Proposition 5.3 and its proof, pp. 137–138, and Section 5.2.2, Proposition 5.4, p. 138: the residual of a minimizer of $\|b - Ax\|_2$ over $x_0 + \mathcal{K}$ is $(I - P) r_0$, where $P$ is the orthogonal projector onto $A\mathcal{K}$. Expanding $P b$ in the orthonormal basis $w_1, \dots, w_k$ of $A\mathcal{K}_k(A, b)$, which gives the two formulas above, is derived here. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- P. Matalon and N. Spillane, Any nonincreasing convergence curves are simultaneously possible for GMRES and weighted GMRES, as well as for left and right preconditioned GMRES, *Found. Comput. Math.* 26 (2026), <https://doi.org/10.1007/s10208-026-09768-4> (not read; unverified); arXiv:2506.17193v2, Section 1, Definition 1, equation (2) and the paragraph before it, p. 4: with a nested orthonormal basis $w_1, \dots, w_m$ of the Krylov residual spaces, $r_i = b - \sum_{j \le i} \langle b, w_j \rangle w_j$ and $|\langle b, w_j \rangle|^2 = \|r_{j-1}\|^2 - \|r_j\|^2$. <https://arxiv.org/abs/2506.17193v2>
