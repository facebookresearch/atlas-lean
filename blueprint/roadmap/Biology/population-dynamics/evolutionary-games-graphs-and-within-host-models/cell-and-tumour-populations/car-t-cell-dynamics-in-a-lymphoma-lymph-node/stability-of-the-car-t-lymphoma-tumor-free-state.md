# Stability of the CAR T lymphoma tumor-free state

This page concerns the dimensionless model of CAR T-cell therapy for a B-cell lymphoma lymph node. It looks at the tumor-free equilibrium, where no lymphoma is left and CAR T inflow balances CAR T loss, and asks when this state is locally stable.

**Model (dimensionless).** Let $C \ge 0$ be the CAR T-cell population and $L \ge 0$ the B-cell lymphoma load in a lymph node, after rescaling, as functions of the rescaled time $t$. With parameters $m_1, m_3 \ge 0$ and $m_2, m_4, m_5 > 0$ (the source says only nonnegative, but $E_1$ below needs $m_4 > 0$), namely $m_1$ (antigen-driven CAR T expansion), $m_2$ (tumor-induced CAR T inactivation), $m_3$ (saturation of inactivation), $m_4$ (CAR T death and efflux) and $m_5$ (tumor killing by CAR T cells),

$$\frac{dC}{dt} = 1 + m_1 \frac{C L}{1 + L} - m_2 \frac{C L}{1 + m_3 C} - m_4 C, \qquad \frac{dL}{dt} = L - m_5 C L,$$

where the constant $1$ is the rescaled inflow of CAR T cells into the node. The tumor-free state $E_1$ is the equilibrium with $L = 0$. The Jacobian at an equilibrium is the matrix of partial derivatives of the two right-hand sides with respect to $C$ and $L$, evaluated there.

**Proposition.** $E_1 = (1/m_4, 0)$ always exists, with Jacobian eigenvalues $-m_4$ and $1 - m_5/m_4$. It is asymptotically stable if $m_5 > m_4$ and unstable if $m_5 < m_4$.

## Expansion

The $L$-equation forces $L = 0$ or $C = 1/m_5$ at equilibrium. On $L = 0$ the $C$-equation gives $C = 1/m_4$, and linearization at $E_1$ is triangular, so its eigenvalues are read off from the diagonal: $-m_4$ for $C$ and the tumor's net per-capita growth $1 - m_5 C = 1 - m_5/m_4$.

## Sources

- S. Sabir, O. León-Triana, S. Serrano, R. Barrio, V. M. Pérez-García, "Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma Lymph Node", Bulletin of Mathematical Biology 87(3) (2025) 40, Proposition 2, <https://doi.org/10.1007/s11538-025-01417-1>, PMCID PMC11805830.
