# Open Michaelis–Menten: global convergence to P0

This page concerns the long-time behaviour of all solutions of the open Michaelis–Menten system with constant substrate inflow. It treats the case where the maximal clearance rate $k_2 e_T$ of the enzyme exceeds the inflow rate $k_0$.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the first quadrant $s \ge 0$, $c \ge 0$

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

Assume the genericity conditions $k_1 \ne 0$, $k_2 \ne 0$, $k_2 e_T \ne k_0$. Under them, (2.4) has the single stationary point $P_0 = \bigl((k_{-1} + k_2)k_0/(k_1(k_2 e_T - k_0)),\ k_0/k_2\bigr)$. Points at infinity are the points on the equator of the Poincaré sphere. This sphere compactifies the $(s,c)$ plane, and each line through the origin corresponds to a pair of antipodal points on the equator.

**Proposition.** If $k_2 e_T > k_0$, every solution in the first quadrant converges to $P_0$. In this case a unique distinguished trajectory, through a saddle at infinity, is a natural candidate for a global slow manifold.

## Expansion

In the strip $c \le e_T$ the divergence $-(k_1(e_T - c) + k_1 s + k_{-1} + k_2)$ is negative, so Bendixson's criterion excludes periodic orbits. Together with the unique node, this gives convergence to $P_0$ when $k_2 e_T > k_0$.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Proposition 2, <https://doi.org/10.3934/math.2021398> (PMC8208640).
