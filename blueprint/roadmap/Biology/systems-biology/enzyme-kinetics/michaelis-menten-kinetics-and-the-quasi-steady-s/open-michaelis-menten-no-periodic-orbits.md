# Open Michaelis–Menten: no periodic orbits

This page asks whether solutions of the planar open Michaelis–Menten system with constant substrate inflow can oscillate. That is, it asks whether the system can have a closed trajectory for some values of its rate constants, degenerate values included.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the $(s,c)$ plane

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

A periodic orbit is the trajectory of a solution of (2.4) that returns to its initial point after a positive time. It is non-constant when it is not a single stationary point.

**Lemma.** Let the rate constants $k_0, k_1, k_{-1}, k_2$ and the total enzyme $e_T$ take any nonnegative values, generic or not. There are no non-constant periodic orbits of (2.4).

## Expansion

In the strip $c \le e_T$ the divergence $-(k_1(e_T - c) + k_1 s + k_{-1} + k_2)$ is negative, so Bendixson's criterion excludes periodic orbits.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(d), <https://doi.org/10.3934/math.2021398> (PMC8208640).
