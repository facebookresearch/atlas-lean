# Existence of CAR T lymphoma coexistence states

This page concerns the dimensionless model of CAR T-cell therapy for a B-cell lymphoma lymph node. Besides the tumor-free state, the model can have equilibria where CAR T cells and lymphoma coexist. The page asks for which parameter values these coexistence states exist.

**Model (dimensionless).** Let $C \ge 0$ be the CAR T-cell population and $L \ge 0$ the B-cell lymphoma load in a lymph node, after rescaling, as functions of the rescaled time $t$. With parameters $m_1, m_3 \ge 0$ and $m_2, m_4, m_5 > 0$ (the source says only nonnegative, but the coexistence states need $m_5 > 0$ and the quadratic needs $m_2 > 0$), namely $m_1$ (antigen-driven CAR T expansion), $m_2$ (tumor-induced CAR T inactivation), $m_3$ (saturation of inactivation), $m_4$ (CAR T death and efflux) and $m_5$ (tumor killing by CAR T cells),

$$\frac{dC}{dt} = 1 + m_1 \frac{C L}{1 + L} - m_2 \frac{C L}{1 + m_3 C} - m_4 C, \qquad \frac{dL}{dt} = L - m_5 C L,$$

where the constant $1$ is the rescaled inflow of CAR T cells into the node.

**Coexistence states.** Any equilibrium other than the tumor-free one ($L = 0$) has $C = 1/m_5$ and $L$ a root of $aL^2 + bL + c = 0$ with

$$a = -\frac{m_2}{1 + m_3/m_5}, \qquad b = m_1 + m_5 - m_4 - \frac{m_2}{1 + m_3/m_5}, \qquad c = m_5 - m_4,$$

giving a high-load state $E_2 = (1/m_5, L_2)$ with $L_2 = (-b - \sqrt\Delta)/(2a)$ and a low-load state $E_3 = (1/m_5, L_3)$ with $L_3 = (-b + \sqrt\Delta)/(2a)$, where $\Delta = b^2 - 4ac$ is the discriminant. $E_2$ and $E_3$ are said to exist when $\Delta \ge 0$, so that $L_2$ and $L_3$ are real. Write $k = m_2/(1 + m_3/m_5)$.

**Proposition.** Consider the coexistence states $E_2$ and $E_3$: they exist iff $m_5 \ge m_4$, or $m_5 < m_4$ and $k \le (m_1 + m_4 - m_5) - 2\sqrt{m_1(m_4 - m_5)}$ or $k \ge (m_1 + m_4 - m_5) + 2\sqrt{m_1(m_4 - m_5)}$.

## Expansion

The $L$-equation forces $L = 0$ or $C = 1/m_5$ at equilibrium. Substituting $C = 1/m_5$ in the $C$-nullcline and multiplying by $m_5(1 + L)$ gives the quadratic. Viewing $\Delta$ as a quadratic in $k$ gives the existence windows. Where $\Delta = 0$ the two coexistence states collide in a saddle-node.

## Sources

- S. Sabir, O. León-Triana, S. Serrano, R. Barrio, V. M. Pérez-García, "Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma Lymph Node", Bulletin of Mathematical Biology 87(3) (2025) 40, Proposition 3, <https://doi.org/10.1007/s11538-025-01417-1>, PMCID PMC11805830.
