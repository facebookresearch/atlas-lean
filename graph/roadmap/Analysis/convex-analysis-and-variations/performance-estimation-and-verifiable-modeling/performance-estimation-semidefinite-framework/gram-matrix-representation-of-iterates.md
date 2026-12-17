# Gram-matrix representation of first-order iterates

For an $N$-step fixed-step linear first-order method in $\mathbb{R}^d$, all iterates $x_k - x_\star$ and gradients $g_k$ are linear combinations of the $N + 2$ column vectors of $P = [x_0 - x_\star,\, g_0,\, g_1,\, \dots,\, g_N]$, so every inner product is linear in the positive semidefinite Gram matrix $G = P^\top P \in \mathbb{S}^{N+2}_+$.

Let $d \ge 1$ and $N \ge 1$, and consider an $N$-step FSLFOM $x_k = x_0 - \sum_{j=0}^{k-1} h_{k, j} g_j$ with reference point $x_\star \in \mathbb{R}^d$ satisfying $g_\star = 0$. By translation invariance of the class $\mathcal{F}_{\mu, L}(\mathbb{R}^d)$ and of the method, we may assume without loss of generality that $x_\star = 0$ and $f(x_\star) = 0$. Define the $d \times (N + 2)$ basis matrix $P$, the $(N + 2) \times (N + 2)$ **Gram matrix** $G$, and the $(N + 1)$-dimensional function-value vector $F$ by

$$
P := \begin{bmatrix} x_0 - x_\star & g_0 & g_1 & \cdots & g_N \end{bmatrix} \in \mathbb{R}^{d \times (N+2)}, \qquad G := P^\top P \in \mathbb{S}^{N+2}_+, \qquad F := \begin{bmatrix} f_0 - f_\star & \cdots & f_N - f_\star \end{bmatrix}^\top \in \mathbb{R}^{N+1}.
$$

For each index $i \in \{0, 1, \dots, N, \star\}$, there exist fixed selector vectors $\mathbf{x}_i, \mathbf{g}_i \in \mathbb{R}^{N+2}$ (determined solely by the step array $\mathbf{h}$) and $\mathbf{f}_i \in \mathbb{R}^{N+1}$ such that $x_i - x_\star = P \mathbf{x}_i$, $g_i = P \mathbf{g}_i$, and $f_i - f_\star = F^\top \mathbf{f}_i$. Consequently, every pairwise squared norm and inner product is a linear functional of $G$:

$$
\langle g_j, x_i - x_j \rangle = \operatorname{tr}\!\left(\frac{\mathbf{g}_j (\mathbf{x}_i - \mathbf{x}_j)^\top + (\mathbf{x}_i - \mathbf{x}_j)\mathbf{g}_j^\top}{2}\, G\right), \qquad \|g_i - g_j\|^2 = \operatorname{tr}\!\bigl((\mathbf{g}_i - \mathbf{g}_j)(\mathbf{g}_i - \mathbf{g}_j)^\top G\bigr).
$$

## Depends on

- [Fixed-step linear first-order methods](fixed-step-first-order-method-class.md)
- [The Performance Estimation Problem](performance-estimation-problem.md)

## Proof depends on

- [Fixed-step linear first-order methods](fixed-step-first-order-method-class.md)
- [The Performance Estimation Problem](performance-estimation-problem.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 3, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.2, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
