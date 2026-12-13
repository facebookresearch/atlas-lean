# Slater's condition for the primal PEP semidefinite program

For any $N$-step fixed-step linear first-order method with $h_{k, k-1} \neq 0$ for all $k = 1, \dots, N$ on $\mathcal{F}_{\mu, L}$ ($0 \le \mu < L < \infty$) and initial bound $\|x_0 - x_\star\|^2 \le R^2$ ($D = R^2 > 0$), the primal PEP SDP admits a strictly feasible point $(G, F)$ with $G \succ 0$ and every inequality strictly satisfied.

Let $0 \le \mu < L < \infty$, let $R > 0$ (so $D = R^2 > 0$), and let $\mathcal{M}$ be an $N$-step FSLFOM whose subdiagonal step coefficients satisfy $h_{k, k-1} \neq 0$ for all $k = 1, \dots, N$. Consider the strictly convex, strictly smooth quadratic function

$$
f(x) := \frac{1}{2} x^\top Q x, \qquad Q = \operatorname{diag}(q_1, \dots, q_{N+2}), \qquad \mu < q_1 < q_2 < \dots < q_{N+2} < L,
$$

with $x_\star = 0$ and initial point $x_0 = \varepsilon (1, \dots, 1)^\top \in \mathbb{R}^{N+2}$ where $0 < \varepsilon < R / \sqrt{N+2}$. Then:

1. Because $h_{k, k-1} \neq 0$ for every $k = 1, \dots, N$, the iterates satisfy $x_k = p_k(Q) x_0$ where $p_k$ is a polynomial of exact degree $k$, so the $N + 2$ vectors $[x_0, Q x_0, Q x_1, \dots, Q x_N]$ correspond to polynomials of degrees $0, 1, \dots, N + 1$ evaluated at the $N + 2$ distinct eigenvalues $q_1, \dots, q_{N+2}$. By the Vandermonde determinant they are linearly independent, so $G = P^\top P \succ 0$ is strictly positive definite.
2. Because the iterate coefficient vectors $\mathbf{x}_i$ ($i \in \{0, \dots, N, \star\}$) have pairwise distinct polynomial degrees, $G \succ 0$ forces $x_i \neq x_j$ for all $i \neq j$. Since $\mu < q_m < L$ for every coordinate $m$, each coordinate residual factors as $\frac{(q_m - \mu)(L - q_m)}{2(L - \mu)}(x_{i, m} - x_{j, m})^2 > 0$ for at least one $m$, so every pairwise $\mathcal{F}_{\mu, L}$ interpolation inequality holds strictly.
3. Finally, $\|x_0 - x_\star\|^2 = (N + 2)\varepsilon^2 < R^2 = D$, so the initial condition also holds strictly.

## Depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Proof depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Rank-constrained Gram-matrix realization](rank-constrained-gram-matrix-realization.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 6, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
