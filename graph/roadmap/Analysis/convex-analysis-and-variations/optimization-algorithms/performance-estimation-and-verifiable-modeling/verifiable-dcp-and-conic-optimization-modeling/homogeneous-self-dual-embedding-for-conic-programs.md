# Homogeneous self-dual embedding for conic optimality and infeasibility certificates

The homogeneous self-dual (HSD) embedding combines a conic program's primal, dual, and zero-gap conditions into a single always-feasible skew-symmetric conic feasibility problem whose solutions with $\tau > 0$ yield verifiable primal-dual optimal pairs and whose solutions with $\kappa > 0$ yield verifiable Farkas infeasibility certificates.

Consider the standard conic program (P)–(D) over a closed convex cone $\mathcal{K} \subseteq E$ with dual cone $\mathcal{K}^*$, linear map $\mathcal{A} \colon E \to F$, and data $(b, c) \in F \times E$. Introduce homogenization scalars $\tau, \kappa \ge 0$ and form the **homogeneous self-dual (HSD) embedding**

$$
\begin{pmatrix} 0 & \mathcal{A}^* & -c \\ -\mathcal{A} & 0 & b \\ c^* & -b^* & 0 \end{pmatrix} \begin{pmatrix} x \\ y \\ \tau \end{pmatrix} + \begin{pmatrix} s \\ 0 \\ \kappa \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \\ 0 \end{pmatrix}, \qquad (x, \tau) \in \mathcal{K} \times \mathbb{R}_{\ge 0}, \qquad (s, \kappa) \in \mathcal{K}^* \times \mathbb{R}_{\ge 0}.
$$

Because the block operator $Q$ is skew-symmetric ($Q^* = -Q$), every solution automatically satisfies $\langle x, s \rangle + \tau \kappa = 0$, hence $\langle x, s \rangle = 0$ and $\tau \kappa = 0$. Therefore every solution with $\tau + \kappa > 0$ falls into exactly one of two mutually exclusive cases:

1. **Optimality certificate ($\tau > 0$, $\kappa = 0$):** Rescaling $(\hat{x}, \hat{y}, \hat{s}) := (x/\tau, y/\tau, s/\tau)$ satisfies $\mathcal{A}\hat{x} = b$, $\hat{x} \in \mathcal{K}$, $\mathcal{A}^*\hat{y} + \hat{s} = c$, $\hat{s} \in \mathcal{K}^*$, and $\langle c, \hat{x} \rangle - \langle b, \hat{y} \rangle = 0$, certifying global primal-dual optimality.
2. **Infeasibility certificate ($\kappa > 0$, $\tau = 0$):** Here $\mathcal{A} x = 0$, $x \in \mathcal{K}$, $\mathcal{A}^* y + s = 0$, $s \in \mathcal{K}^*$, and $\langle c, x \rangle - \langle b, y \rangle = -\kappa < 0$. Hence either $\langle b, y \rangle > 0$ (certifying strong primal infeasibility since $-\mathcal{A}^* y = s \in \mathcal{K}^*$), or $\langle c, x \rangle < 0$ (certifying strong dual infeasibility since $\mathcal{A} x = 0$ and $x \in \mathcal{K}$), or both.

## Depends on

- [Verifiable primal-dual optimality certificates for LP, SOCP, and SDP](conic-primal-dual-optimality-certificates.md)
- [Conic Farkas-type infeasibility certificates for LP, SOCP, and SDP](farkas-type-infeasibility-certificates-for-socp-and-sdp.md)

## Proof depends on

- [Verifiable primal-dual optimality certificates for LP, SOCP, and SDP](conic-primal-dual-optimality-certificates.md)
- [Conic Farkas-type infeasibility certificates for LP, SOCP, and SDP](farkas-type-infeasibility-certificates-for-socp-and-sdp.md)

## Sources

- Y. Ye, M. J. Todd, and S. Mizuno, "An $O(\sqrt{n}L)$-iteration homogeneous and self-dual linear programming algorithm," *Mathematics of Operations Research* 19(1):53–67, 1994, Section 2, [doi:10.1287/moor.19.1.53](https://doi.org/10.1287/moor.19.1.53).
- B. O'Donoghue, E. Chu, N. Parikh, and S. Boyd, "Conic optimization via operator splitting and homogeneous self-dual embedding," *Journal of Optimization Theory and Applications* 169(3):1042–1068, 2016, Section 2.1, [doi:10.1007/s10957-016-0892-3](https://doi.org/10.1007/s10957-016-0892-3).
