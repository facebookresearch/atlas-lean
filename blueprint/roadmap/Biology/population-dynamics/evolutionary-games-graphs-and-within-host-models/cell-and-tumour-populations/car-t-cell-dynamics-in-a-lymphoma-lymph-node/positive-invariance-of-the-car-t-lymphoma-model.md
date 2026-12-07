# Positive invariance of the CAR T lymphoma model

This page concerns a dimensionless two-population model of CAR T-cell therapy for a B-cell lymphoma in a lymph node. It asks whether solutions that start with nonnegative CAR T-cell and lymphoma populations stay in the biologically meaningful region at all later times.

**Model (dimensionless).** Let $C$ be the CAR T-cell population and $L$ the B-cell lymphoma load in a lymph node, after rescaling, as functions of the rescaled time $t$. With nonnegative parameters $m_1, m_2, m_3, m_4, m_5 \ge 0$, namely $m_1$ (antigen-driven CAR T expansion), $m_2$ (tumor-induced CAR T inactivation), $m_3$ (saturation of inactivation), $m_4$ (CAR T death and efflux) and $m_5$ (tumor killing by CAR T cells),

$$\frac{dC}{dt} = 1 + m_1 \frac{C L}{1 + L} - m_2 \frac{C L}{1 + m_3 C} - m_4 C, \qquad \frac{dL}{dt} = L - m_5 C L,$$

where the constant $1$ is the rescaled inflow of CAR T cells into the node. The nonnegative quadrant is the set of states $(C, L)$ with $C \ge 0$ and $L \ge 0$. A set of states is positively invariant when every solution that starts in it stays in it at all later times.

**Proposition.** The nonnegative quadrant is positively invariant: for any initial data $(C(0), L(0))$ with $C(0) \ge 0$ and $L(0) \ge 0$, the trajectory of the system stays in the nonnegative quadrant for all $t \ge 0$.

## Sources

- S. Sabir, O. León-Triana, S. Serrano, R. Barrio, V. M. Pérez-García, "Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma Lymph Node", Bulletin of Mathematical Biology 87(3) (2025) 40, Proposition 1, <https://doi.org/10.1007/s11538-025-01417-1>, PMCID PMC11805830.
