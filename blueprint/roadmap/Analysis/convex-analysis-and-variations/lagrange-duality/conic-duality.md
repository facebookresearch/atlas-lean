# Weak duality and strong duality for conic programs

Let $E$ and $F$ be finite-dimensional real inner-product spaces, $K$ a closed convex cone in $E$, $K^* = \{y : \langle y, x\rangle \ge 0 \ \forall x \in K\}$ its dual cone, $A : E \to F$ linear with adjoint $A^*$, $b \in F$ and $c \in E$. For the primal $\min\{\langle c, x\rangle : Ax = b,\ x \in K\}$ and the dual $\max\{\langle b, y\rangle : c - A^*y \in K^*\}$, every primal feasible $x$ and dual feasible $y$ satisfy $\langle b, y\rangle \le \langle c, x\rangle$. If the primal value is finite and some feasible $x$ lies in the interior of $K$, the dual optimum is attained and equals the primal value.

## Expansion

Proof prerequisites:

- [Weak duality](dual-value-le-primal-value.md): weak duality.

## Remarks

The source's claims beyond the statement above.

- Boyd and Vandenberghe state the dual for a proper cone (closed, convex, pointed, with nonempty interior), §5.9.1, Example 5.12, pp. 266–267: "where $A \in \mathbf R^{m\times n}$, $b \in \mathbf R^m$, and $K \subseteq \mathbf R^n$ is a proper cone. [...] Strong duality obtains if the Slater condition holds, i.e., there is an $x \succ_K 0$ with $Ax = b$." The statement above holds for every closed convex cone.
- Special cases, §4.6.1–4.6.2, p. 168: "When $K$ is the nonnegative orthant, the conic form problem reduces to a linear program", and "When $K$ is $\mathbf S^k_+$, the cone of positive semidefinite $k \times k$ matrices, the associated conic form problem is called a semidefinite program (SDP)".

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, <https://web.stanford.edu/~boyd/cvxbook/>, §5.9.1 and Example 5.12, pp. 264–267 (generalized inequalities: weak duality and Slater's condition), and §4.6.1–4.6.2, p. 168 (conic form problems and semidefinite programs)
