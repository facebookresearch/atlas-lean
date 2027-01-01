# Local stability of the disease-free equilibrium of the SIR model with saturated incidence and treatment

This page is about the disease-free equilibrium of an SIR model with saturated incidence, saturated treatment and constant vaccination and treatment levels. It asks for which values of the basic reproduction number this equilibrium is locally stable or unstable.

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

**Theorem.** $A_1$ is locally asymptotically stable if $R_0 < 1$ and unstable if $R_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)
- [Lyapunov's indirect method, instability](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Proof sketch

Local stability of the disease-free equilibrium follows from the sign of the single nontrivial eigenvalue $\beta A/(d+u_1) - (D + ru_2)$.

## Sources

- Jayanta Kumar Ghosh, Uttam Ghosh, M. H. A. Biswas and Susmita Sarkar, "Qualitative Analysis and Optimal Control Strategy of an SIR Model with Saturated Incidence and Treatment", arXiv:1807.05954 (2018), Section 3 (Lemma 2), Section 4, Theorems 1–2, <https://doi.org/10.48550/arXiv.1807.05954>. Published version: Differential Equations and Dynamical Systems 31(1) (2023), 53–67, <https://doi.org/10.1007/s12591-019-00486-8>; the locator above refers to the arXiv version.
