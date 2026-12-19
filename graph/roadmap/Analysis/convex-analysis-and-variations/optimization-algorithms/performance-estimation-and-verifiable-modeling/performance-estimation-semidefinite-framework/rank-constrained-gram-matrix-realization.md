# Rank-constrained Gram-matrix realization

A real symmetric matrix $G \in \mathbb{S}^m$ admits a factorization $G = P^\top P$ for some matrix $P \in \mathbb{R}^{d \times m}$ if and only if $G$ is positive semidefinite and $\operatorname{rank}(G) \le d$.

Let $m, d \ge 1$ and let $G \in \mathbb{S}^m$ be a real symmetric $m \times m$ matrix. There exists $P \in \mathbb{R}^{d \times m}$ such that $G = P^\top P$ if and only if $G \succeq 0$ and $\operatorname{rank}(G) \le d$.

Proof: if $G = P^\top P$ with $P \in \mathbb{R}^{d \times m}$, then $v^\top G v = \|Pv\|_2^2 \ge 0$ for all $v \in \mathbb{R}^m$, so $G \succeq 0$, and $\operatorname{rank}(G) = \operatorname{rank}(P) \le \min(d, m) \le d$. Conversely, suppose $G \succeq 0$ with $r := \operatorname{rank}(G) \le d$. By the spectral decomposition of real symmetric matrices, $G = Q \Lambda Q^\top$ where $Q \in \mathbb{R}^{m \times m}$ is orthogonal and $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_r, 0, \dots, 0)$ with $\lambda_1, \dots, \lambda_r > 0$. Setting the first $r$ rows of $P \in \mathbb{R}^{d \times m}$ to $\operatorname{diag}(\sqrt{\lambda_1}, \dots, \sqrt{\lambda_r}) Q_{:, 1:r}^\top$ and the remaining $d - r$ rows to zero yields $P^\top P = Q \Lambda Q^\top = G$. Furthermore, any two realizations $P_1, P_2 \in \mathbb{R}^{d \times m}$ of the same Gram matrix $G$ differ only by a left orthogonal transformation $P_2 = U P_1$ ($U \in O(d)$).

## Depends on

- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Rank of a bilinear form via its Gram matrix](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/rank-of-a-bilinear-form/bilin-form-rank-eq-matrix-rank.md)

## Sources

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012, Theorem 7.2.10, [doi:10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.2, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
