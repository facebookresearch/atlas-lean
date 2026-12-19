# Dual Performance Estimation semidefinite program

The Lagrangian dual of the primal PEP semidefinite program minimizes the worst-case bound $\tau D$ over nonnegative interpolation multipliers $\lambda_{ij} \ge 0$ and $\tau \ge 0$ subject to a linear matrix inequality $S(\lambda, \tau) \succeq 0$ and an exact affine balance of function values.

For the primal PEP semidefinite program (P-PEP) with objective $\operatorname{tr}(C G) + c^\top F$, interpolation constraints $\operatorname{tr}(A_{ij} G) + a_{ij}^\top F \le 0$ ($i \neq j$ in $I = \{0, \dots, N, \star\}$), initial bound $\operatorname{tr}(B G) + b^\top F \le D$ ($D > 0$), and $G \in \mathbb{S}^{N+2}_+$, introduce nonnegative Lagrange multipliers $\lambda = (\lambda_{ij})_{i \neq j} \ge 0$ and $\tau \ge 0$. The **dual slack matrix** is the symmetric $(N + 2) \times (N + 2)$ matrix

$$
S(\lambda, \tau) := \tau B - C + \sum_{i \neq j} \lambda_{ij} A_{ij} \in \mathbb{S}^{N+2}.
$$

The **dual PEP semidefinite program** is

$$
\text{(D-PEP)} \qquad \inf_{\lambda \ge 0,\; \tau \ge 0} \bigl\{\, \tau D : S(\lambda, \tau) \succeq 0,\;\; \tau b - c + \sum_{i \neq j} \lambda_{ij} a_{ij} = 0 \,\bigr\}.
$$

In the primal problem, feasible points correspond to worst-case functions (lower bounds on the worst-case performance); in the dual problem, every feasible pair $(\lambda, \tau)$ encodes a linear combination of the interpolation inequalities together with a positive semidefinite quadratic remainder $S(\lambda, \tau) \succeq 0$, certifying an upper bound $\tau D$ on the algorithm's worst-case error.

## Depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)

## Proof depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 3.1, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.3, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
