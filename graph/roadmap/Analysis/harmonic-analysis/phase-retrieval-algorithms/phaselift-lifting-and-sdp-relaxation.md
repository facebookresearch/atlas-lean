# PhaseLift matrix lifting and semidefinite relaxation

PhaseLift linearizes quadratic intensity measurements $|\langle x, a_j \rangle|^2$ by lifting the unknown signal $x \in \mathbb{K}^n$ to the rank-one positive semidefinite matrix $X = x x^*$ and relaxing the non-convex rank constraint to convex trace minimization over the positive semidefinite cone.

Let $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $n, m \ge 1$, and let $a_1, \dots, a_m \in \mathbb{K}^n$ be measurement vectors with observed squared magnitudes $b_j = |\langle x_0, a_j \rangle|^2 \ge 0$ ($j = 1, \dots, m$). Define the linear measurement operator $\mathcal{A} \colon \mathbb{H}^n(\mathbb{K}) \to \mathbb{R}^m$ on Hermitian (or real symmetric) $n \times n$ matrices by

$$
(\mathcal{A}(X))_j = \operatorname{tr}(a_j a_j^* X) = \langle X a_j, a_j \rangle, \qquad j = 1, \dots, m.
$$

Then $b_j = |\langle x, a_j \rangle|^2$ for all $j$ if and only if $X = x x^*$ satisfies $X \succeq 0$, $\operatorname{rank}(X) \le 1$, and $\mathcal{A}(X) = b$, eliminating the global phase ambiguity completely since $(e^{i\theta} x)(e^{i\theta} x)^* = x x^*$. Because the nuclear norm $\|X\|_*$ coincides with $\operatorname{tr}(X)$ on the positive semidefinite cone $X \succeq 0$, the **PhaseLift semidefinite programming (SDP) relaxation** solves the convex problem

$$
\min_{X \in \mathbb{H}^n(\mathbb{K})} \operatorname{tr}(X) \qquad \text{subject to} \qquad \mathcal{A}(X) = b, \quad X \succeq 0.
$$

When noisy measurements $b = \mathcal{A}(x_0 x_0^*) + \eta$ are given, the noise-tolerant variant minimizes $\operatorname{tr}(X) + \lambda \|\mathcal{A}(X) - b\|_1$ (or $\|\mathcal{A}(X) - b\|_1$ alone over $X \succeq 0$ when $\operatorname{tr}(X)$ is implicitly controlled by the measurement operator).

## Depends on

- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)
- [Nuclear norm](../../approximation-theory/low-rank-matrix-recovery/nuclear-norm.md)
- [Trace dominates each eigenvalue of a positive-semidefinite matrix](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/eigenvalues-le-re-trace.md)

## Proof depends on

- [Nuclear norm](../../approximation-theory/low-rank-matrix-recovery/nuclear-norm.md)
- [Trace dominates each eigenvalue of a positive-semidefinite matrix](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/eigenvalues-le-re-trace.md)

## Sources

- E. J. Candès, T. Strohmer, and V. Voroninski, *PhaseLift: Exact and stable signal recovery from magnitude measurements via convex programming*, Comm. Pure Appl. Math. 66 (2013), 1241–1274, §1–§2, [doi:10.1002/cpa.21432](https://doi.org/10.1002/cpa.21432).
- E. J. Candès and X. Li, *Solving quadratic equations via PhaseLift when there are about as many equations as unknowns*, Found. Comput. Math. 14 (2014), 1017–1026, §1, [doi:10.1007/s10208-013-9162-z](https://doi.org/10.1007/s10208-013-9162-z).
