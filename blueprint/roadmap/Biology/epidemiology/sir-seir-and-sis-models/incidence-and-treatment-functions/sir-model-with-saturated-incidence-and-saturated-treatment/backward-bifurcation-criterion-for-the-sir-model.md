# Backward bifurcation criterion for the SIR model with saturated incidence and treatment

This page is about an SIR model with saturated incidence, saturated treatment and constant vaccination and treatment levels. It asks for a condition on the parameters that is necessary and sufficient for the endemic equilibria to bifurcate backward at the threshold $R_0 = 1$.

**Model.** With constant recruitment $A > 0$, natural death $d > 0$, disease death $\delta \ge 0$, natural recovery $\gamma \ge 0$, transmission rate $\beta > 0$, inhibitory factor $\alpha \ge 0$, cure rate $r > 0$, treatment-saturation parameter $b \ge 0$, and constant vaccination and treatment levels $u_1, u_2 \in [0,1]$, consider

$$
\begin{aligned}
\frac{dS}{dt} &= A - \frac{\beta SI}{1+\alpha I} - dS - u_1S, \\
\frac{dI}{dt} &= \frac{\beta SI}{1+\alpha I} - (d+\delta+\gamma)I - \frac{ru_2I}{1+bu_2I}, \\
\frac{dR}{dt} &= \frac{ru_2I}{1+bu_2I} + \gamma I + u_1S - dR.
\end{aligned}
$$

The maximal treatment supply per unit time is $r/b$. The disease-free equilibrium is $A_1 = \left(\frac{A}{d+u_1}, 0, \frac{u_1A}{d(d+u_1)}\right)$. Write $D = d + \delta + \gamma$. The next-generation matrix gives

$$
R_0 = \frac{\beta A}{(d+u_1)(D + ru_2)}.
$$

**Endemic equilibria.** The infective level of an endemic equilibrium is a positive root of $C_1I^2 + C_2I + C_3 = 0$ with

$$
C_1 = bu_2D\{\beta + \alpha(d+u_1)\}, \quad C_2 = bu_2\{(d+u_1)D - \beta A\} + (D + ru_2)\{\beta + \alpha(d+u_1)\}, \quad C_3 = (d+u_1)(D+ru_2)(1 - R_0).
$$

A backward bifurcation at $R_0 = 1$ means that the branch of endemic equilibria that leaves $A_1$ at $R_0 = 1$ exists for $R_0 < 1$.

**Theorem.** The system has a **backward bifurcation** at $R_0 = 1$ if and only if

$$
(ru_2 + D)(ru_2 + D + \alpha A) < bru_2^2A.
$$

The criterion shows that a large treatment-saturation parameter $b$, meaning scarce treatment capacity, is what produces bistability. Without treatment saturation ($b = 0$) the bifurcation is always forward.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

Substitute $\beta = R_0(d+u_1)(D+ru_2)/A$ into $C_1, C_2, C_3$, so that the endemic branch is a curve $I = I(R_0)$ through $(R_0, I) = (1, 0)$. Implicit differentiation of $C_1I^2 + C_2I + C_3 = 0$ at $(1,0)$ gives

$$
\left.\frac{\partial I}{\partial R_0}\right|_{R_0=1,\,I=0} = \frac{A(D + ru_2)}{(D+ru_2)(D+ru_2+\alpha A) - bru_2^2A}.
$$

The bifurcation is backward exactly when this slope is negative, which gives the theorem.

## Sources

- Jayanta Kumar Ghosh, Uttam Ghosh, M. H. A. Biswas and Susmita Sarkar, "Qualitative Analysis and Optimal Control Strategy of an SIR Model with Saturated Incidence and Treatment", arXiv:1807.05954 (2018), Section 5, Theorem 5, <https://doi.org/10.48550/arXiv.1807.05954>. Published version: Differential Equations and Dynamical Systems 31(1) (2023), 53–67, <https://doi.org/10.1007/s12591-019-00486-8>; the locator above refers to the arXiv version.
