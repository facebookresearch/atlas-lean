# Gerchberg–Saxton alternating projections and error-reduction monotonicity

The Gerchberg–Saxton (or Fienup error-reduction) algorithm seeks a signal consistent with observed measurement magnitudes by alternating the orthogonal projection onto the linear range of the frame analysis operator with the non-convex metric projection onto the magnitude constraint set, guaranteeing monotone non-increase of the magnitude residual.

Let $\mathcal{H}$ be a Hilbert space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $\Phi = (e_i)_{i \in I}$ be a frame for $\mathcal{H}$ with analysis operator $C \colon \mathcal{H} \to \ell^2(I)$ (with closed range $R = \operatorname{im}(C) \subseteq \ell^2(I)$ and orthogonal projection $P_R = C S^{-1} C^*$), and let $b = (b_i)_{i \in I} \in \ell^2(I)$ with $b_i \ge 0$ be target magnitudes. Define the non-convex magnitude constraint set

$$
M = \bigl\{ u \in \ell^2(I) : |u_i| = b_i \text{ for all } i \in I \bigr\}.
$$

A nearest-point (metric) projection $P_M \colon \ell^2(I) \to M$ replaces each coordinate's modulus by $b_i$ while preserving its phase:

$$
(P_M u)_i = \begin{cases} b_i \dfrac{u_i}{|u_i|} & \text{if } u_i \ne 0, \\ b_i & \text{if } u_i = 0. \end{cases}
$$

Starting from any signal estimate $x_0 \in \mathcal{H}$ with range initialization $u_0 = C x_0 \in R$, the **Gerchberg–Saxton alternating projections** iteration produces $v_k = P_M u_k$ and $u_{k+1} = P_R v_k$ (equivalently in signal space, $x_{k+1} = S^{-1} C^* P_M(C x_k)$ with $u_k = C x_k \in R$ for all $k \ge 0$).

**Error-reduction monotonicity.** Because $u_k \in R$ for all $k \ge 0$ and $P_M, P_R$ are metric projections onto $M$ and $R$, every step $k \ge 0$ obeys

$$
\|u_{k+1} - P_M u_{k+1}\|_{\ell^2} \le \|u_{k+1} - v_k\|_{\ell^2} = \|P_R v_k - v_k\|_{\ell^2} \le \|u_k - v_k\|_{\ell^2} = \|u_k - P_M u_k\|_{\ell^2},
$$

so the magnitude discrepancy $\||C x_k| - b\|_{\ell^2} = \|u_k - P_M u_k\|_{\ell^2}$ is monotonically non-increasing for every signal initialization $x_0 \in \mathcal{H}$ (for an arbitrary initialization $u_0 \in \ell^2(I)$ outside $R$, the same monotone chain holds for all $k \ge 1$, though non-convexity of $M$ still allows stagnation at non-global fixed points in general).

## Depends on

- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)
- [Frame operator, canonical dual, and minimal-norm reconstruction](../gabor-frames/hilbert-frame-operator-and-canonical-dual.md)
- [Orthogonal projection onto a closed subspace](../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md)

## Proof depends on

- [Frame operator, canonical dual, and minimal-norm reconstruction](../gabor-frames/hilbert-frame-operator-and-canonical-dual.md)
- [Orthogonal projection onto a closed subspace](../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md)

## Sources

- J. R. Fienup, *Phase retrieval algorithms: a comparison*, Appl. Opt. 21 (1982), 2758–2769, §II, [doi:10.1364/AO.21.002758](https://doi.org/10.1364/AO.21.002758).
- H. H. Bauschke, P. L. Combettes, and D. R. Luke, *Phase retrieval, error reduction algorithm, and Fienup variants: a view from convex optimization*, J. Opt. Soc. Am. A 19 (2002), 1334–1345, §3–§4, [doi:10.1364/JOSAA.19.001334](https://doi.org/10.1364/JOSAA.19.001334).
