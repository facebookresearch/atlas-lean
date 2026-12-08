# Semidefinite programming duality under Slater's condition

For finite-dimensional semidefinite programs in standard conic form, weak duality always holds, strict feasibility (Slater's condition) guarantees zero duality gap and dual attainment, and primal–dual optimal pairs satisfy the matrix complementary slackness condition $X S = 0$.

Let $\mathbb{S}^n$ be the space of real $n \times n$ symmetric matrices ($n \ge 1$) with Frobenius inner product $\langle A, B \rangle = \operatorname{tr}(A B)$ and positive semidefinite cone $\mathbb{S}_+^n = \{ X \in \mathbb{S}^n : X \succeq 0 \}$. Given $C, A_1, \dots, A_m \in \mathbb{S}^n$ and $b \in \mathbb{R}^m$, consider the primal and dual semidefinite programs:

$$
p^* = \sup \bigl\{ \langle C, X \rangle : \langle A_i, X \rangle = b_i \; (i = 1, \dots, m),\; X \succeq 0 \bigr\},
$$

$$
d^* = \inf \left\{ b^\top y : S(y) := \sum_{i=1}^m y_i A_i - C \succeq 0,\; y \in \mathbb{R}^m \right\}.
$$

1. (**Weak duality**) For every primal feasible $X \succeq 0$ and dual feasible $(y, S)$ with $S = \sum_i y_i A_i - C \succeq 0$, $b^\top y - \langle C, X \rangle = \langle S, X \rangle \ge 0$, so $p^* \le d^*$.
2. (**Strong duality under Slater's condition**) If $p^*$ is finite and there exists a strictly feasible primal matrix $X_0 \succ 0$ with $\langle A_i, X_0 \rangle = b_i$ for all $i$, then $p^* = d^*$ and the dual infimum $d^*$ is attained. Dually, if $d^*$ is finite and there exists $y_0 \in \mathbb{R}^m$ with $\sum_i (y_0)_i A_i - C \succ 0$, then $p^* = d^*$ and the primal supremum $p^*$ is attained.
3. (**Complementary slackness**) Feasible $X \succeq 0$ and $(y, S)$ with $S \succeq 0$ satisfy $\langle C, X \rangle = b^\top y$ if and only if $\langle S, X \rangle = 0$, which (since $X, S \succeq 0$) is equivalent to the matrix equation $X S = 0$.

Note that unlike linear programming, without Slater's condition a feasible finite SDP can exhibit a nonzero duality gap or fail to attain its optimum.

## Proof idea

The PSD cone $\mathbb{S}_+^n$ is closed, convex, pointed, and self-dual under the Frobenius inner product ($\langle S, X \rangle = \operatorname{tr}(S^{1/2} X S^{1/2}) \ge 0$, with equality iff $S^{1/2} X S^{1/2} = 0$, equivalently $X S = 0$). Weak duality (1) and complementary slackness (3) follow immediately from $b^\top y - \langle C, X \rangle = \langle S, X \rangle$. Part (2) is the specialization of conic strong duality under Slater's condition because the interior of $\mathbb{S}_+^n$ is the cone of strictly positive definite matrices $\mathbb{S}_{++}^n$.

## Depends on

- [Weak duality and strong duality for conic programs](../../../Analysis/convex-analysis-and-variations/lagrange-duality/conic-duality.md)
- [Strong duality under Slater's condition](../../../Analysis/convex-analysis-and-variations/lagrange-duality/dual-value-eq-primal-value-of-slater.md)

## Proof depends on

- [Weak duality and strong duality for conic programs](../../../Analysis/convex-analysis-and-variations/lagrange-duality/conic-duality.md)
- [Strong duality under Slater's condition](../../../Analysis/convex-analysis-and-variations/lagrange-duality/dual-value-eq-primal-value-of-slater.md)

## Sources

- L. Vandenberghe and S. Boyd, "Semidefinite programming", *SIAM Review* 38(1) (1996), 49–95 (§3.1), <https://doi.org/10.1137/1038003>
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §5.9, <https://web.stanford.edu/~boyd/cvxbook/>
- B. Gärtner and J. Matoušek, *Approximation Algorithms and Semidefinite Programming*, Springer, 2012, Ch. 4 (§4.2), <https://doi.org/10.1007/978-3-642-22015-9>
