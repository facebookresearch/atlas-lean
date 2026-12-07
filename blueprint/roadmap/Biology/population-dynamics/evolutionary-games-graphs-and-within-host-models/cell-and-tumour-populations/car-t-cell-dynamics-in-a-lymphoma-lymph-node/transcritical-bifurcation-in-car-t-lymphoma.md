# Transcritical bifurcation in CAR T lymphoma

This page concerns the dimensionless model of CAR T-cell therapy for a B-cell lymphoma lymph node. It asks what happens to the equilibria when the killing parameter $m_5$ crosses the CAR T loss parameter $m_4$, and which coexistence state meets the tumor-free state there.

**Model (dimensionless).** Let $C \ge 0$ be the CAR T-cell population and $L \ge 0$ the B-cell lymphoma load in a lymph node, after rescaling, as functions of the rescaled time $t$. With parameters $m_1, m_3 \ge 0$ and $m_2, m_4, m_5 > 0$ (the source says only nonnegative, but $E_1$ below needs $m_4 > 0$, the coexistence states need $m_5 > 0$ and the quadratic needs $m_2 > 0$), namely $m_1$ (antigen-driven CAR T expansion), $m_2$ (tumor-induced CAR T inactivation), $m_3$ (saturation of inactivation), $m_4$ (CAR T death and efflux) and $m_5$ (tumor killing by CAR T cells),

$$\frac{dC}{dt} = 1 + m_1 \frac{C L}{1 + L} - m_2 \frac{C L}{1 + m_3 C} - m_4 C, \qquad \frac{dL}{dt} = L - m_5 C L,$$

where the constant $1$ is the rescaled inflow of CAR T cells into the node.

**Equilibria.** The tumor-free state is $E_1 = (1/m_4, 0)$. Any other equilibrium has $C = 1/m_5$ and $L$ a root of $aL^2 + bL + c = 0$ with

$$a = -\frac{m_2}{1 + m_3/m_5}, \qquad b = m_1 + m_5 - m_4 - \frac{m_2}{1 + m_3/m_5}, \qquad c = m_5 - m_4,$$

giving a high-load state $E_2 = (1/m_5, L_2)$ with $L_2 = (-b - \sqrt\Delta)/(2a)$ and a low-load state $E_3 = (1/m_5, L_3)$ with $L_3 = (-b + \sqrt\Delta)/(2a)$, where $\Delta = b^2 - 4ac$.

**Theorem.** At $m_4 = m_5$ the tumor-free state exchanges stability with $E_2$ if $m_2 > m_1(1 + m_3/m_5)$ and with $E_3$ if $m_2 < m_1(1 + m_3/m_5)$, in a transcritical bifurcation.

## Expansion

At $m_5 = m_4$ we have $c = 0$, so one root of the quadratic is $L = 0$ and the corresponding coexistence state merges with $E_1$; which one ($E_2$ or $E_3$) is decided by the sign of $b$, that is, by comparing $m_2$ with $m_1(1 + m_3/m_5)$.

## Sources

- S. Sabir, O. León-Triana, S. Serrano, R. Barrio, V. M. Pérez-García, "Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma Lymph Node", Bulletin of Mathematical Biology 87(3) (2025) 40, Theorem 5, <https://doi.org/10.1007/s11538-025-01417-1>, PMCID PMC11805830.
