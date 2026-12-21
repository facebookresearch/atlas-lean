# Verifiable primal-dual optimality certificates for LP, SOCP, and SDP

For any conic linear program over a closed convex cone $\mathcal{K}$ (in particular LP over $\mathbb{R}^n_{\ge 0}$, SOCP over products of $\mathcal{Q}^{n_i+1}$, and SDP over $\mathbb{S}^n_+$), a primal-dual triple $(x, y, s)$ satisfying primal feasibility, dual feasibility, and zero duality gap $\langle c, x \rangle = \langle b, y \rangle$ is a self-contained certificate of global optimality.

Let $E, F$ be finite-dimensional real inner-product spaces, let $\mathcal{K} \subseteq E$ be a closed convex cone with dual cone $\mathcal{K}^* \subseteq E$, let $\mathcal{A} \colon E \to F$ be linear with adjoint $\mathcal{A}^* \colon F \to E$, and let $b \in F$, $c \in E$. Consider the primal-dual pair

$$
\text{(P)} \quad \inf_{x \in E} \bigl\{\,\langle c, x \rangle : \mathcal{A} x = b,\; x \in \mathcal{K}\,\bigr\}, \qquad \text{(D)} \quad \sup_{y \in F,\, s \in E} \bigl\{\,\langle b, y \rangle : \mathcal{A}^* y + s = c,\; s \in \mathcal{K}^*\,\bigr\}.
$$

Suppose a candidate triple $(x, y, s) \in E \times F \times E$ satisfies:

1. **Primal feasibility:** $\mathcal{A} x = b$ and $x \in \mathcal{K}$;
2. **Dual feasibility:** $\mathcal{A}^* y + s = c$ and $s \in \mathcal{K}^*$;
3. **Zero duality gap (complementary slackness):** $\langle c, x \rangle - \langle b, y \rangle = \langle x, s \rangle = 0$.

Then $x$ is globally optimal for (P), $(y, s)$ is globally optimal for (D), and $p^\star = d^\star = \langle c, x \rangle = \langle b, y \rangle$. Proof is immediate from the weak-duality identity $\langle c, \tilde{x} \rangle - \langle b, \tilde{y} \rangle = \langle \tilde{x}, \tilde{s} \rangle \ge 0$ for all primal feasible $\tilde{x}$ and dual feasible $(\tilde{y}, \tilde{s})$. Crucially, verifying this certificate requires no regularity or Slater hypothesis and no trust in the solver that produced $(x, y, s)$: for LP it checks entrywise nonnegativity, for SOCP Euclidean norm inequalities, and for SDP Cholesky/eigenvalue PSD checks on $x$ and $s$.

## Depends on

- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)
- [Second-order cone, rotated Lorentz cone, and self-duality](second-order-cone-and-self-duality.md)
- [Self-duality of the PSD cone and generalized Schur complement equivalence](psd-cone-self-duality-and-generalized-schur-complement.md)
- [Zero-gap rational LP certificate gives optimality](../../../convex-programs-and-certificates/rational-lp-gap-checker/optimal-of-checks-zero.md)

## Proof depends on

- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)
- [Second-order cone, rotated Lorentz cone, and self-duality](second-order-cone-and-self-duality.md)
- [Self-duality of the PSD cone and generalized Schur complement equivalence](psd-cone-self-duality-and-generalized-schur-complement.md)

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 5.9, [book site](https://web.stanford.edu/~boyd/cvxbook/).
- L. Vandenberghe and S. Boyd, "Semidefinite programming," *SIAM Review* 38(1):49–95, 1996, Section 3, [doi:10.1137/1038003](https://doi.org/10.1137/1038003).
- H. Wolkowicz, R. Saigal, and L. Vandenberghe (eds.), *Handbook of Semidefinite Programming*, Kluwer, 2000, Chapter 4, [doi:10.1007/978-1-4615-4381-7](https://doi.org/10.1007/978-1-4615-4381-7).
