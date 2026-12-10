# Open Michaelis–Menten: approach to the QSS curve

This page asks how fast and how closely solutions of the open Michaelis–Menten system with constant substrate inflow approach the quasi-steady-state curve. That curve is the set where the complex concentration has zero rate of change, and the answer bears on when the standard quasi-steady-state approximation is accurate.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the first quadrant $s \ge 0$, $c \ge 0$

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

The open standard quasi-steady-state approximation (sQSSA) replaces $c$ by $w(s) = k_1 e_T s/(k_1 s + k_{-1} + k_2)$, giving $\dot s = k_0 - k_2 e_T s/(K_M + s)$ with $K_M = (k_{-1} + k_2)/k_1$. Let $\psi(s,c) = k_1(e_T - c)s - (k_{-1} + k_2)c$. The QSS curve is the graph $c = w(s)$, which is the relevant component of the zero set $\psi = 0$. A wedge is a positively invariant region of the strip $s \ge 0$, $0 \le c \le e_T$. It is bounded by the nullcline $\psi = 0$ of $c$ and the nullcline $k_0 - k_1(e_T - c)s + k_{-1}c = 0$ of $s$.

**Proposition.** On a suitable invariant wedge around $\psi = 0$, the squared distance to the QSS curve relaxes with fast time constant $(k_{-1} + k_2)^{-1}$ to a level of order $\varepsilon_*^2$, where

$$\varepsilon_* = \frac{k_0\, k_1 e_T}{(k_{-1} + k_2)^2}.$$

## Expansion

Taking $\varepsilon_*$ small (for instance small total enzyme relative to $K_M$ with moderate inflow) justifies replacing $c$ by $w(s)$ after a fast transient of duration about $(k_{-1} + k_2)^{-1}$.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Section 4.4, Eq. (4.16), <https://doi.org/10.3934/math.2021398> (PMC8208640).
