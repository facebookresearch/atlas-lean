# Lifting conic optimality and infeasibility certificates back to DCP problems

Given a verifiable primal-dual optimality, suboptimality, or strong infeasibility certificate for the conic canonicalization $(P_{\text{conic}})$ of a DCP-compliant problem $(P)$, explicit projection and dual-retrieval maps recover a valid optimality, lower-bound, or infeasibility certificate for $(P)$ itself.

Let $(P)$ be a DCP-compliant minimization problem with objective $f_0(x)$ and constraints $g_r(x) \le 0$ ($r = 1, \dots, m$), $H x = h$, and let $(P_{\text{conic}})$ be its recursive conic graph-implementation canonicalization over cone $\mathcal{K}$.

**Lifting optimality and suboptimality certificates:** If $(w, y, s)$ is a primal-dual feasible triple for $(P_{\text{conic}})$ with duality gap $\varepsilon = \langle c, w \rangle - \langle b, y \rangle \ge 0$, then extracting the original decision block $x := \Pi_x(w)$ yields a primal feasible point of $(P)$ satisfying

$$
\langle b, y \rangle \le \operatorname{val}(P_{\text{conic}}) = \operatorname{val}(P) \le f_0(x) \le \langle c, w \rangle = \langle b, y \rangle + \varepsilon.
$$

In particular, $\varepsilon = 0$ certifies that $x$ is globally optimal for $(P)$ with optimal value $\langle b, y \rangle$, and the dual variables associated with the original constraint blocks yield valid Lagrange multipliers for $(P)$ whenever the canonicalization preserves constraint qualification.

**Lifting strong infeasibility certificates:** If $y$ satisfies $-\mathcal{A}^* y \in \mathcal{K}^*$ and $\langle b, y \rangle > 0$ for $(P_{\text{conic}})$, then $(P_{\text{conic}})$ is infeasible; because every feasible point $x$ of $(P)$ lifts to a feasible point of $(P_{\text{conic}})$, the conic Farkas certificate $y$ simultaneously certifies that $(P)$ itself is infeasible.

Proof combines exactness of recursive conic canonicalization with soundness of conic primal-dual and Farkas certificates. This closes the end-to-end verification pipeline from user-level DCP syntax down to low-level conic solver certificates and back.

## Depends on

- [Exactness of recursive conic canonicalization for DCP problems](soundness-of-epigraph-canonicalization-for-monotone-compositions.md)
- [Verifiable primal-dual optimality certificates for LP, SOCP, and SDP](conic-primal-dual-optimality-certificates.md)
- [Quantitative suboptimality certificates for conic programs](conic-suboptimality-gap-and-kkt-residual-bounds.md)
- [Conic Farkas-type infeasibility certificates for LP, SOCP, and SDP](farkas-type-infeasibility-certificates-for-socp-and-sdp.md)

## Proof depends on

- [Exactness of recursive conic canonicalization for DCP problems](soundness-of-epigraph-canonicalization-for-monotone-compositions.md)
- [Quantitative suboptimality certificates for conic programs](conic-suboptimality-gap-and-kkt-residual-bounds.md)
- [Conic Farkas-type infeasibility certificates for LP, SOCP, and SDP](farkas-type-infeasibility-certificates-for-socp-and-sdp.md)

## Sources

- A. Agrawal, R. Verschueren, S. Diamond, and S. Boyd, "A rewriting system for convex optimization problems," *Journal of Control and Decision* 5(1):42–60, 2018, Section 4, [doi:10.1080/23307706.2017.1397554](https://doi.org/10.1080/23307706.2017.1397554).
- M. Grant and S. Boyd, "Graph implementations for nonsmooth convex programs," in *Recent Advances in Learning and Control*, LNCIS 371:95–110, Springer, 2008, Section 4, [doi:10.1007/978-1-84800-155-8_7](https://doi.org/10.1007/978-1-84800-155-8_7).
