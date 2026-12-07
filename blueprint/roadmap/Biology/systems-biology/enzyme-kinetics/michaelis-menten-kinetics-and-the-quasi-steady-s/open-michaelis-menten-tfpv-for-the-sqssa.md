# Open Michaelis–Menten: TFPV for the sQSSA

This page asks which parameter values of the open Michaelis–Menten system with constant substrate inflow are Tikhonov–Fenichel parameter values from which singular perturbation theory yields the standard quasi-steady-state approximation.

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$ into product $P$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. Here $k_1$, $k_{-1}$, $k_2$ are rate constants and $s$, $e$, $c$ are the concentrations of $S$, $E$, $C$. With total enzyme $e_T = e + c$ conserved, mass action gives on the first quadrant $s \ge 0$, $c \ge 0$

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

The open standard quasi-steady-state approximation (sQSSA) replaces $c$ by $w(s) = k_1 e_T s/(k_1 s + k_{-1} + k_2)$, giving $\dot s = k_0 - k_2 e_T s/(K_M + s)$ with $K_M = (k_{-1} + k_2)/k_1$. A Tikhonov–Fenichel parameter value (TFPV) is a parameter value at which the set of stationary points of (2.4) has positive dimension, so that it contains a critical manifold. In addition, a generic small perturbation of the parameters must produce a normally hyperbolic invariant slow manifold. Perturbing along a curve in parameter space that starts at a TFPV then gives a singular perturbation reduction.

**Proposition.** The singular-perturbation (Tikhonov–Fenichel) parameter values relevant to the sQSSA are $k_0 = e_T = 0$ with the other rates positive, that is, with $k_1 > 0$, $k_{-1} > 0$ and $k_2 > 0$.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Section 3.1 (Eq. (3.4)) and Section 7, <https://doi.org/10.3934/math.2021398> (PMC8208640).
