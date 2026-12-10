# Open Michaelis–Menten: unbounded substrate growth

This page concerns the long-time behaviour of solutions of the open Michaelis–Menten system with constant substrate inflow. It treats the case where the inflow rate $k_0$ exceeds the maximal clearance rate $k_2 e_T$ of the enzyme.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the first quadrant $s \ge 0$, $c \ge 0$

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

Assume the genericity conditions $k_1 \ne 0$, $k_2 \ne 0$, $k_2 e_T \ne k_0$. Under them, (2.4) has the single stationary point $P_0 = \bigl((k_{-1} + k_2)k_0/(k_1(k_2 e_T - k_0)),\ k_0/k_2\bigr)$. Points at infinity are the points on the equator of the Poincaré sphere. This sphere compactifies the $(s,c)$ plane, and each line through the origin corresponds to a pair of antipodal points on the equator.

**Proposition.** If $k_2 e_T < k_0$ (inflow exceeds the maximal clearance rate), every solution in the first quadrant has $s(t) \to \infty$ with $c(t) \to e_T$: substrate accumulates without bound while the enzyme saturates. In this case a unique distinguished trajectory, from $P_0$ to infinity, is a natural candidate for a global slow manifold.

## Expansion

When $k_2 e_T < k_0$ the only finite equilibrium leaves the quadrant. Compactifying on the Poincaré sphere shows that the point at infinity in the direction $c = e_T$ attracts the quadrant.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Proposition 3 and Remark 4, <https://doi.org/10.3934/math.2021398> (PMC8208640).
