# Open Michaelis–Menten: unique stationary point

This page concerns the stationary points of the planar open Michaelis–Menten system with constant substrate inflow. It asks how many stationary points there are for generic rate constants, where they lie, and what type they are.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the $(s,c)$ plane

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

The first quadrant is $s \ge 0$, $c \ge 0$, and the second quadrant is $s < 0$, $c \ge 0$. A stationary point is a point where both right-hand sides of (2.4) vanish.

**Lemma.** Under the genericity conditions $k_1 \ne 0$, $k_2 \ne 0$, $k_2 e_T \ne k_0$ there is exactly one stationary point

$$P_0 = \Bigl(\frac{(k_{-1} + k_2)k_0}{k_1(k_2 e_T - k_0)},\ \frac{k_0}{k_2}\Bigr),$$

lying in the first quadrant (an attracting node) iff $k_2 e_T > k_0$ and in the second quadrant (a saddle) iff $k_2 e_T < k_0$.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(a), (b), <https://doi.org/10.3934/math.2021398> (PMC8208640).
