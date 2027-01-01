# Stability of the endemic equilibria of the SIR model with saturated incidence and treatment

This page is about the endemic equilibria of an SIR model with saturated incidence, saturated treatment and constant vaccination and treatment levels, both for $R_0 > 1$ and for $R_0$ just below 1. It asks which of these equilibria are stable and which are unstable.

**Model.** With constant recruitment $A > 0$, natural death $d > 0$, disease death $\delta \ge 0$, natural recovery $\gamma \ge 0$, transmission rate $\beta > 0$, inhibitory factor $\alpha \ge 0$, cure rate $r > 0$, treatment-saturation parameter $b \ge 0$, and constant vaccination and treatment levels $u_1, u_2 \in [0,1]$, consider

$$
\begin{aligned}
\frac{dS}{dt} &= A - \frac{\beta SI}{1+\alpha I} - dS - u_1S, \\
\frac{dI}{dt} &= \frac{\beta SI}{1+\alpha I} - (d+\delta+\gamma)I - \frac{ru_2I}{1+bu_2I}, \\
\frac{dR}{dt} &= \frac{ru_2I}{1+bu_2I} + \gamma I + u_1S - dR.
\end{aligned}
$$

The disease-free equilibrium is $A_1 = \left(\frac{A}{d+u_1}, 0, \frac{u_1A}{d(d+u_1)}\right)$. Write $D = d + \delta + \gamma$. The next-generation matrix gives

$$
R_0 = \frac{\beta A}{(d+u_1)(D + ru_2)}.
$$

**Endemic equilibria.** The infective level of an endemic equilibrium is a positive root of $C_1I^2 + C_2I + C_3 = 0$ with

$$
C_1 = bu_2D\{\beta + \alpha(d+u_1)\}, \quad C_2 = bu_2\{(d+u_1)D - \beta A\} + (D + ru_2)\{\beta + \alpha(d+u_1)\}, \quad C_3 = (d+u_1)(D+ru_2)(1 - R_0).
$$

So there is exactly one endemic equilibrium if $R_0 > 1$, none if $R_0 < 1$ and $C_2 > 0$, and two if $R_0 < 1$, $C_2 < 0$ and $C_2^2 > 4C_1C_3$.

The backward-bifurcation condition is $(ru_2 + D)(ru_2 + D + \alpha A) < bru_2^2A$. By [Backward bifurcation criterion for the SIR model with saturated incidence and treatment](backward-bifurcation-criterion-for-the-sir-model.md), it holds exactly when the system has a backward bifurcation at $R_0 = 1$.

**Theorem.** If $R_0 > 1$ and $\beta \ge \max\{rbu_2^2, r\alpha u_2\}$, the unique endemic equilibrium is locally asymptotically stable. If the backward-bifurcation condition holds, there is $R_0^* < 1$ such that for $R_0^* < R_0 < 1$ there are two endemic equilibria: the one with fewer infectives is unstable, and the one with more infectives is locally asymptotically stable when $\beta \ge \max\{rbu_2^2, r\alpha u_2\}$. It then coexists with the stable disease-free equilibrium.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Backward bifurcation criterion for the SIR model with saturated incidence and treatment](backward-bifurcation-criterion-for-the-sir-model.md)
- [Local stability of the disease-free equilibrium of the SIR model with saturated incidence and treatment](local-stability-of-the-disease-free-equilibrium.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Backward bifurcation criterion for the SIR model with saturated incidence and treatment](backward-bifurcation-criterion-for-the-sir-model.md)

## Sources

- Jayanta Kumar Ghosh, Uttam Ghosh, M. H. A. Biswas and Susmita Sarkar, "Qualitative Analysis and Optimal Control Strategy of an SIR Model with Saturated Incidence and Treatment", arXiv:1807.05954 (2018), Section 3 (Lemma 2, equilibrium quadratic), Section 5, Theorem 6, <https://doi.org/10.48550/arXiv.1807.05954>. Published version: Differential Equations and Dynamical Systems 31(1) (2023), 53–67, <https://doi.org/10.1007/s12591-019-00486-8>; the locator above refers to the arXiv version.
