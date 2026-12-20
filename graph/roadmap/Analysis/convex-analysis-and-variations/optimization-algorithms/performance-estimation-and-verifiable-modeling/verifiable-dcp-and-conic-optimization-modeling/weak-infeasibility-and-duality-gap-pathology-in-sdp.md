# Weak infeasibility and nonzero duality gaps in semidefinite programming

Unlike polyhedral linear programming, finite-dimensional semidefinite programs can be weakly infeasible (infeasible with no strong Farkas certificate) or simultaneously primal- and dual-feasible with a strictly positive finite duality gap when Slater's condition fails.

Both pathologies occur already in dimensions $2$ and $3$:

**Weakly infeasible $2 \times 2$ SDP (no strong Farkas certificate):** Consider the constraint system

$$
X = \begin{pmatrix} x_{11} & x_{12} \\ x_{12} & x_{22} \end{pmatrix} \in \mathbb{S}^2_+, \qquad x_{11} = 0, \qquad 2 x_{12} = 1.
$$

Any $X \in \mathbb{S}^2_+$ with $x_{11} = 0$ satisfies $\det X = -x_{12}^2 \ge 0$, forcing $x_{12} = 0$, so the system is **infeasible**. Yet for every $\varepsilon > 0$, the matrix $X_\varepsilon = \begin{pmatrix} \varepsilon & 1/2 \\ 1/2 & 1/(4\varepsilon) \end{pmatrix} \in \mathbb{S}^2_+$ has $x_{11} = \varepsilon \to 0$ and $2 x_{12} = 1$, so $b = (0, 1) \in \overline{\mathcal{A}(\mathbb{S}^2_+)} \setminus \mathcal{A}(\mathbb{S}^2_+)$. Any candidate Farkas vector $y = (y_1, y_2)$ with $-\mathcal{A}^* y = \begin{pmatrix} -y_1 & -y_2 \\ -y_2 & 0 \end{pmatrix} \succeq 0$ must have $y_2 = 0$, giving $\langle b, y \rangle = y_2 = 0$: no strong Farkas certificate exists.

**Feasible $3 \times 3$ SDP with nonzero finite duality gap:** Minimize $X_{22}$ over $X \in \mathbb{S}^3_+$ subject to $X_{11} = 0$ and $X_{22} + 2 X_{13} = 1$. Since $X \succeq 0$ and $X_{11} = 0$ force $X_{13} = 0$, every primal feasible $X$ has $X_{22} = 1$ (attained at $X = \operatorname{diag}(0, 1, 0)$), so $p^\star = 1$. In the dual, maximize $y_2$ subject to $S = \begin{pmatrix} -y_1 & 0 & -y_2 \\ 0 & 1 - y_2 & 0 \\ -y_2 & 0 & 0 \end{pmatrix} \succeq 0$. Because $S_{33} = 0$ forces $S_{13} = -y_2 = 0$, every dual feasible $(y_1, y_2)$ has $y_2 = 0$ (attained at $(0, 0)$), so $d^\star = 0 < 1 = p^\star$.

These counterexamples demonstrate that Slater's condition in conic strong duality and closedness of $\mathcal{A}(\mathcal{K})$ in conic Farkas' lemma cannot be dropped for SDPs (and analogously for SOCPs).

## Depends on

- [Conic Farkas-type infeasibility certificates for LP, SOCP, and SDP](farkas-type-infeasibility-certificates-for-socp-and-sdp.md)
- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)

## Proof depends on

- [Conic Farkas-type infeasibility certificates for LP, SOCP, and SDP](farkas-type-infeasibility-certificates-for-socp-and-sdp.md)
- [Self-duality of the PSD cone and generalized Schur complement equivalence](psd-cone-self-duality-and-generalized-schur-complement.md)

## Sources

- L. Vandenberghe and S. Boyd, "Semidefinite programming," *SIAM Review* 38(1):49–95, 1996, Section 3, [doi:10.1137/1038003](https://doi.org/10.1137/1038003).
- G. Pataki, "Strong duality in conic linear programming: facial reduction and extended duals," in *Computational and Analytical Mathematics*, Springer, 2013, Section 2, [doi:10.1007/978-1-4614-7621-4_28](https://doi.org/10.1007/978-1-4614-7621-4_28).
- M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak infeasibility in conic linear programming," *Mathematical Programming* 167(2):435–480, 2018, Example 1, [doi:10.1007/s10107-017-1136-5](https://doi.org/10.1007/s10107-017-1136-5).
