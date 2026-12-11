# Dual-certificate optimality criterion for PhaseLift

A rank-one lifted signal $X_0 = x_0 x_0^*$ is the unique optimal solution of the PhaseLift semidefinite program whenever the measurement operator $\mathcal{A}$ is injective on the tangent space $T$ to rank-one Hermitian matrices at $X_0$ and admits a strict dual certificate in $\operatorname{im}(\mathcal{A}^*)$.

Let $x_0 \in \mathbb{K}^n \setminus \{0\}$ ($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$), let $X_0 = x_0 x_0^*$, and define the tangent subspace $T \subset \mathbb{H}^n(\mathbb{K})$ to the manifold of rank-one Hermitian matrices at $X_0$ by

$$
T = \bigl\{ x_0 h^* + h x_0^* : h \in \mathbb{K}^n \bigr\},
$$

with orthogonal projection $P_T$ and complementary projection $P_{T^\perp}$ onto $T^\perp = \{H \in \mathbb{H}^n(\mathbb{K}) : H x_0 = 0\}$ under the Frobenius inner product $\langle X, Y \rangle_F = \operatorname{tr}(X Y)$. Suppose that:

1. (**Tangent-space injectivity.**) $\ker(\mathcal{A}) \cap T = \{0\}$.
2. (**Dual certificate.**) There exists $\lambda \in \mathbb{R}^m$ such that $Y = \mathcal{A}^*(\lambda) = \sum_{j=1}^m \lambda_j a_j a_j^*$ satisfies $P_T Y = P_T I$ and $P_{T^\perp} Y \prec P_{T^\perp} I$ (meaning $I - Y \succeq 0$ and $\langle (I - Y) v, v \rangle > 0$ for every nonzero $v \perp x_0$).

Then $X_0 = x_0 x_0^*$ is the unique minimizer of the PhaseLift SDP $\min \{\operatorname{tr}(X) : \mathcal{A}(X) = \mathcal{A}(X_0),\ X \succeq 0\}$.

Indeed, for any feasible $X = X_0 + H \succeq 0$ with $\mathcal{A}(H) = 0$, one has $P_{T^\perp} H = P_{T^\perp} X \succeq 0$ and $\langle Y, H \rangle_F = \langle \lambda, \mathcal{A}(H) \rangle = 0$, so $\operatorname{tr}(X) - \operatorname{tr}(X_0) = \operatorname{tr}((I - Y) H) = \operatorname{tr}(P_{T^\perp}(I - Y) P_{T^\perp} H) \ge 0$, with equality forcing $P_{T^\perp} H = 0$, hence $H \in T \cap \ker(\mathcal{A}) = \{0\}$.

## Depends on

- [PhaseLift matrix lifting and semidefinite relaxation](phaselift-lifting-and-sdp-relaxation.md)
- [Exact recovery by nuclear norm minimization under restricted isometry](../../approximation-theory/low-rank-matrix-recovery/nuclear-norm-lt-of-is-restricted-isometr.md)

## Proof depends on

- [PhaseLift matrix lifting and semidefinite relaxation](phaselift-lifting-and-sdp-relaxation.md)
- [Nuclear norm](../../approximation-theory/low-rank-matrix-recovery/nuclear-norm.md)
- [Trace dominates each eigenvalue of a positive-semidefinite matrix](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/eigenvalues-le-re-trace.md)

## Sources

- E. J. Candès, T. Strohmer, and V. Voroninski, *PhaseLift: Exact and stable signal recovery from magnitude measurements via convex programming*, Comm. Pure Appl. Math. 66 (2013), 1241–1274, §2–§3, [doi:10.1002/cpa.21432](https://doi.org/10.1002/cpa.21432).
- E. J. Candès and X. Li, *Solving quadratic equations via PhaseLift when there are about as many equations as unknowns*, Found. Comput. Math. 14 (2014), 1017–1026, §2, [doi:10.1007/s10208-013-9162-z](https://doi.org/10.1007/s10208-013-9162-z).
