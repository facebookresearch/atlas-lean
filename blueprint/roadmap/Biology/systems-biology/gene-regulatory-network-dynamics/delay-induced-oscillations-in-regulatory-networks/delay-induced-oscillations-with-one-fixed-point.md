# Delay-induced oscillations with one fixed point

This page is about two-component activator–inhibitor systems with one delayed cross-regulation and only one steady state. It asks when a long delay makes the system oscillate instead of settling to that steady state.

**Setting.** Consider a two-component regulatory system $\dot x = f(x)$, with $x = (x_1, x_2)$ and $f = (f_1, f_2)$. Its components are monotone in each regulator (each interaction is purely activating or purely inhibiting) and its solutions are bounded. Introduce a delay $\tau \ge 0$ in one cross-regulation, e.g. $\dot x_1 = f_1(x_1, x_2(t-\tau))$, $\dot x_2 = f_2(x_1, x_2)$. A fixed point $x^*$ is a constant solution, $f(x^*) = 0$. At $x^*$, let $a_{ij} = \partial f_i / \partial x_j$ be the Jacobian entries evaluated at $x^*$ (for $a_{12}$, the derivative in the delayed argument). The characteristic equation is

$$\Delta(\lambda, \tau) = (\lambda - a_{11})(\lambda - a_{22}) - a_{12}a_{21}e^{-\lambda\tau} = 0.$$

The fixed point $x^*$ is stable for a delay $\tau$ when every root $\lambda$ of $\Delta(\cdot, \tau)$ has negative real part, and unstable when some root has positive real part.

The system is an **activator–inhibitor oscillator**: its signed Jacobian is $\begin{pmatrix} + & - \\ + & - \end{pmatrix}$, with $x_1$ the activator, $a_{22} < 0$ and $a_{12}a_{21} < 0$. The activator nullcline is the curve $f_1(x_1, x_2) = 0$ in the $(x_1, x_2)$-plane. A fixed point lies between its extrema (its minimum and its maximum) exactly when $a_{11} > 0$.

The system has sustained oscillations when its solutions converge to a stable limit cycle, that is, a non-constant periodic solution that attracts the solutions near it.

**Theorem.** Let $x^*$ be stable for $\tau = 0$. In particular, when $x^*$ is the only fixed point and lies between the extrema of the activator nullcline ($a_{11} > 0$), a sufficiently long delay yields sustained oscillations.

## Depends on

- [Delay instability of activator–inhibitor systems](delay-instability-of-activator-inhibitor-systems.md)

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)
- [Delay instability of activator–inhibitor systems](delay-instability-of-activator-inhibitor-systems.md)

## Expansion

Eigenvalues depend continuously on $\tau$, and every delay-driven crossing is from left to right. So the first crossing is a Hopf bifurcation. The Poincaré–Bendixson theorem in two dimensions turns local instability of the unique fixed point into global convergence to a periodic orbit.

Without delay, two-component systems need autocatalysis for oscillations. The delay replaces the required time-scale separation.

## Sources

- N. Radde, "The impact of time delays on the robustness of biological oscillators and the effect of bifurcations on the inverse problem", EURASIP Journal on Bioinformatics and Systems Biology 2009 (2009) 327503, Section 2.2, Corollary 1 and the paragraph after Figure 5, <https://doi.org/10.1155/2009/327503>, PMCID PMC3192793.
