# Open Michaelis–Menten: wider QSS reduction range

This page compares two ways to justify the standard quasi-steady-state approximation for the open Michaelis–Menten system with constant substrate inflow. One is near-invariance of the QSS curve, and the other is singular perturbation from Tikhonov–Fenichel parameter values. It asks which applies on the larger parameter set.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the first quadrant $s \ge 0$, $c \ge 0$

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

The closed mechanism is the case $k_0 = 0$. The open standard quasi-steady-state approximation (sQSSA) replaces $c$ by $w(s) = k_1 e_T s/(k_1 s + k_{-1} + k_2)$, giving $\dot s = k_0 - k_2 e_T s/(K_M + s)$ with $K_M = (k_{-1} + k_2)/k_1$. Let $\psi(s,c) = k_1(e_T - c)s - (k_{-1} + k_2)c$. The QSS curve is the graph $c = w(s)$, the relevant component of the zero set $\psi = 0$, where $\dot c = 0$. A QSS parameter value is a parameter value at which the QSS curve is invariant for (2.4). QSS reduction replaces $c$ by $w(s)$ for parameters that are small perturbations of a QSS parameter value, so that the QSS curve is nearly invariant. A Tikhonov–Fenichel parameter value (TFPV) is a parameter value at which the set of stationary points of (2.4) contains a critical manifold, and a generic small perturbation produces a normally hyperbolic slow manifold. Singular perturbation reduction is the reduction obtained by perturbing from a TFPV.

**Theorem.** For the open mechanism (2.4), in contrast to the closed mechanism QSS reduction is justified on a wider parameter set ($e_T$ small, $k_0$ not small) than singular perturbation reduction.

## Expansion

Higher-order slow-manifold expansions show the singular-perturbation regime gives the more accurate reduction.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Remark 2(a) and Section 7, <https://doi.org/10.3934/math.2021398> (PMC8208640).
