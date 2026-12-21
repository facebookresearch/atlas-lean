# Quantitative suboptimality certificates for conic programs

Every primal-dual feasible triple $(x, y, s)$ of a conic linear program certifies a rigorous two-sided bracket $\langle b, y \rangle \le d^\star \le p^\star \le \langle c, x \rangle$ with suboptimality at most $\varepsilon = \langle x, s \rangle$, and on symmetric cones zero gap is equivalent to Jordan-algebraic complementarity.

Let $\mathcal{K} \subseteq E$ be a closed convex cone in a finite-dimensional real inner-product space $E$, and let $(x, y, s)$ be primal-dual feasible for the conic program (P)–(D) ($\mathcal{A} x = b$, $x \in \mathcal{K}$, $\mathcal{A}^* y + s = c$, $s \in \mathcal{K}^*$).

**Quantitative $\varepsilon$-optimality certificate:** Let $\varepsilon := \langle c, x \rangle - \langle b, y \rangle = \langle x, s \rangle \ge 0$. Then both the primal and dual suboptimality gaps are certified to be at most $\varepsilon$:

$$
0 \le \langle c, x \rangle - p^\star \le \varepsilon, \qquad 0 \le d^\star - \langle b, y \rangle \le \varepsilon, \qquad \langle b, y \rangle \le d^\star \le p^\star \le \langle c, x \rangle.
$$

**Strengthened complementarity on symmetric cones:** When $\mathcal{K}$ is $\mathbb{R}^n_{\ge 0}$, $\mathcal{Q}^{n+1}$, or $\mathbb{S}^n_+$, the scalar condition $\langle x, s \rangle = 0$ implies the stronger structural identities:

- for LP ($x, s \in \mathbb{R}^n_{\ge 0}$): $x_i s_i = 0$ for every coordinate $i$;
- for SOCP ($x = (x_0, \bar{x}), s = (s_0, \bar{s}) \in \mathcal{Q}^{n+1}$): $x_0 s_0 + \langle \bar{x}, \bar{s} \rangle = 0$ and $x_0 \bar{s} + s_0 \bar{x} = 0$;
- for SDP ($X, S \in \mathbb{S}^n_+$): $\operatorname{tr}(X S) = 0 \iff X S = S X = 0$ (so $X$ and $S$ share an orthonormal eigenbasis with disjoint supports).

Proof of the SDP complementarity equivalence: write $X = R^\top R$ and $S = Q^\top Q$; then $\operatorname{tr}(X S) = \operatorname{tr}(Q R^\top R Q^\top) = \|R Q^\top\|_F^2 = 0 \iff R Q^\top = 0 \iff X S = R^\top (R Q^\top) Q = 0$.

## Depends on

- [Verifiable primal-dual optimality certificates for LP, SOCP, and SDP](conic-primal-dual-optimality-certificates.md)
- [Real soundness of a rational LP certificate check](../../../convex-programs-and-certificates/rational-lp-gap-checker/real-feasible-and-gap-le-of-checks.md)
- [Factored certificate gives a lower bound for the semidefinite program](../../../convex-programs-and-certificates/factored-semidefinite-programming-lower-bound/factored-certificate-mem-lower-bounds.md)

## Proof depends on

- [Verifiable primal-dual optimality certificates for LP, SOCP, and SDP](conic-primal-dual-optimality-certificates.md)
- [Self-duality of the PSD cone and generalized Schur complement equivalence](psd-cone-self-duality-and-generalized-schur-complement.md)

## Sources

- F. Alizadeh and D. Goldfarb, "Second-order cone programming," *Mathematical Programming* 95(1):3–51, 2003, Lemma 15, [doi:10.1007/s10107-002-0339-5](https://doi.org/10.1007/s10107-002-0339-5).
- L. Vandenberghe and S. Boyd, "Semidefinite programming," *SIAM Review* 38(1):49–95, 1996, Section 3, [doi:10.1137/1038003](https://doi.org/10.1137/1038003).
