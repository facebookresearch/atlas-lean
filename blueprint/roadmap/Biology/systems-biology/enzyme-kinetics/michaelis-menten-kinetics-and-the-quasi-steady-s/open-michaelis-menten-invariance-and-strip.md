# Open Michaelis–Menten: invariance and strip

This page concerns where solutions of the open Michaelis–Menten mechanism with constant substrate inflow can go. It asks whether the concentrations stay nonnegative, whether solutions exist for all forward time, and whether the complex concentration settles below the total enzyme.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the first quadrant $s \ge 0$, $c \ge 0$

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

**Lemma.** The first quadrant is positively invariant and solutions exist for all $t \ge 0$; if $k_{-1} + k_2 > 0$ they enter the invariant strip $c \le e_T$.

## Expansion

Adding the two equations gives $\dot s + \dot c \le k_0$, so solutions stay bounded on finite intervals. Also $\dot c \le -(k_{-1} + k_2)e_T$ whenever $c \ge e_T$, which gives the strip.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(c), <https://doi.org/10.3934/math.2021398> (PMC8208640).
