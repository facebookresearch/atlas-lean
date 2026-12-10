# Exactness of the PEP SDP without dimension relaxation

Whenever the ambient Euclidean dimension satisfies $d \ge N + 2$ (more generally, $d$ is at least the Gram matrix dimension $m$), the rank constraint $\operatorname{rank}(G) \le d$ is vacuous, so the Drori–Teboulle PEP semidefinite program equals the exact worst-case performance of the method in $\mathbb{R}^d$.

Let $0 \le \mu < L < \infty$, let $N \ge 1$, let $D > 0$, let $\mathcal{M}$ be an $N$-step FSLFOM with Gram matrix size $m = N + 2$ (representing $x_0 - x_\star, g_0, \dots, g_N$), and suppose the ambient dimension satisfies $d \ge N + 2$ (or $H$ is any real Hilbert space with $\dim H \ge N + 2$). Then the PEP semidefinite program (P-PEP) is **exact without relaxation**:

$$
w(\mathcal{M}, \mathcal{F}_{\mu, L}, N, D, d) = \operatorname{val}(\text{P-PEP}).
$$

Proof: the inequality $w(\mathcal{M}, \mathcal{F}_{\mu, L}, N, D, d) \le \operatorname{val}(\text{P-PEP})$ holds in every dimension by the Drori–Teboulle SDP lifting. Conversely, let $(G, F) \in \mathbb{S}^{N+2}_+ \times \mathbb{R}^{N+1}$ be any feasible solution of (P-PEP). Since $G$ is an $(N + 2) \times (N + 2)$ matrix, its rank automatically satisfies $\operatorname{rank}(G) \le N + 2 \le d$. By rank-constrained Gram-matrix realization, there exists $P \in \mathbb{R}^{d \times (N+2)}$ with $P^\top P = G$. Reading off $x_i - x_\star := P \mathbf{x}_i$, $g_i := P \mathbf{g}_i$, and $f_i := F^\top \mathbf{f}_i$ yields a tuple in $\mathbb{R}^d$ satisfying every pairwise $\mathcal{F}_{\mu, L}$ interpolation inequality, the FSLFOM update equations, and the initial bound $\mathcal{I} \le D$. By sufficiency of the Taylor–Hendrickx–Glineur interpolation theorem, there exists $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ realizing $(x_i, g_i, f_i)$ with the exact same objective value $\operatorname{tr}(CG) + c^\top F$. Taking the supremum establishes equality.

## Depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Rank-constrained Gram-matrix realization](rank-constrained-gram-matrix-realization.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Proof depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Rank-constrained Gram-matrix realization](rank-constrained-gram-matrix-realization.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 5, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Theorem 3.16, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
