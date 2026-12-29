# Global stability of the disease-free equilibrium of the SIR model with saturated incidence and treatment

This page is about the disease-free equilibrium of an SIR model with saturated incidence, saturated treatment and constant vaccination and treatment levels. It asks under which conditions on the parameters every solution tends to this equilibrium.

**Model.** With constant recruitment $A > 0$, natural death $d > 0$, disease death $\delta \ge 0$, natural recovery $\gamma \ge 0$, transmission rate $\beta > 0$, inhibitory factor $\alpha \ge 0$, cure rate $r > 0$, treatment-saturation parameter $b \ge 0$, and constant vaccination and treatment levels $u_1, u_2 \in [0,1]$, consider

$$
\begin{aligned}
\frac{dS}{dt} &= A - \frac{\beta SI}{1+\alpha I} - dS - u_1S, \\
\frac{dI}{dt} &= \frac{\beta SI}{1+\alpha I} - (d+\delta+\gamma)I - \frac{ru_2I}{1+bu_2I}, \\
\frac{dR}{dt} &= \frac{ru_2I}{1+bu_2I} + \gamma I + u_1S - dR.
\end{aligned}
$$

The region $\Omega = \{(S,I,R) : S, I, R \ge 0,\ S + I + R \le A/d\}$ is positively invariant, and the disease-free equilibrium is $A_1 = \left(\frac{A}{d+u_1}, 0, \frac{u_1A}{d(d+u_1)}\right)$. Write $D = d + \delta + \gamma$. The next-generation matrix gives

$$
R_0 = \frac{\beta A}{(d+u_1)(D + ru_2)}.
$$

**Theorem.** If $R_0 < 1$ and $\alpha \ge bu_2$, $A_1$ is globally asymptotically stable in $\Omega$: it is locally asymptotically stable, and every solution with initial data in $\Omega$ tends to $A_1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Local stability of the disease-free equilibrium of the SIR model with saturated incidence and treatment](local-stability-of-the-disease-free-equilibrium.md)

## Sources

- Jayanta Kumar Ghosh, Uttam Ghosh, M. H. A. Biswas and Susmita Sarkar, "Qualitative Analysis and Optimal Control Strategy of an SIR Model with Saturated Incidence and Treatment", arXiv:1807.05954 (2018), Section 3 (Lemmas 1–2), Section 4, Theorem 3, <https://doi.org/10.48550/arXiv.1807.05954>. Published version: Differential Equations and Dynamical Systems 31(1) (2023), 53–67, <https://doi.org/10.1007/s12591-019-00486-8>; the locator above refers to the arXiv version.
