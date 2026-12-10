# Open Michaelis–Menten: QSS parameter values

This page asks for which parameter values the quasi-steady-state (QSS) curve of the open Michaelis–Menten system with constant substrate inflow is an invariant set of the full system. The QSS curve is the set where the complex concentration has zero rate of change.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the first quadrant $s \ge 0$, $c \ge 0$

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

The open standard quasi-steady-state approximation (sQSSA) replaces $c$ by $w(s) = k_1 e_T s/(k_1 s + k_{-1} + k_2)$. Let $\psi(s,c) = k_1(e_T - c)s - (k_{-1} + k_2)c$, which is the right-hand side of the equation for $\dot c$. A QSS parameter value is a parameter value at which the QSS curve is an invariant set of (2.4).

**Proposition.** The QSS curve, the graph $c = w(s)$, is the relevant component of the zero set $\psi = 0$; it is invariant for (2.4) exactly when $e_T = 0$, or $k_1 = 0$, or $k_0 = k_2 = 0$, or $k_{-1} = k_2 = 0$. In the last case $\psi = k_1(e_T - c)s$ is reducible: the component $\{c = e_T\}$, which is the graph $c = w(s) = e_T$ for $s > 0$, is invariant, but the component $\{s = 0\}$ is not when $k_0 k_1 e_T \ne 0$ (there $\dot s = k_0$), so the full zero set is not; for instance with $k_0 = k_1 = e_T = 1$ the solution through $(0,0)$ leaves $\{s(1-c) = 0\}$.

## Expansion

Restrict the Lie derivative of $\psi$ along (2.4) to $\psi = 0$, where $\dot c = \psi = 0$ and $\dot s = k_0 - k_2 c$. There it equals $\partial_s\psi\,\dot s = k_1(e_T - c)(k_0 - k_2 c)$. Invariance requires this to vanish on the whole curve, which yields the listed cases. For $k_{-1} = k_2 = 0$ it equals $k_0 k_1 (e_T - c)$. This vanishes on the component $c = e_T$ but equals $k_0 k_1 e_T$ on the component $s = 0$ (the value $1$ at the origin in the example above), so only the first component is invariant.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Section 4.2, Proposition 1 and Remark 2, <https://doi.org/10.3934/math.2021398> (PMC8208640).
