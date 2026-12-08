# Mass-action bistability and convergence with C = 0

This page asks which steady states the full mass-action model of autophosphorylation at a single site can have without an external kinase, how they appear as the parameters change, and how its solutions behave as time goes to infinity.

A protein has an unphosphorylated form X (concentration $x$) and a phosphorylated form Y ($y$). X phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), Y phosphorylates X ($X + Y \to 2Y$, rate $k_8$), an external kinase E (concentration $e$) phosphorylates X through a complex XE ($d$), and a phosphatase F (concentration $f$) dephosphorylates Y through a complex YF ($c$). With positive reaction constants $k_1,\dots,k_8$ the mass-action equations are

$$
\begin{aligned}
\dot x &= -k_1x^2 + k_4 c - k_5 e x + k_6 d - k_8 x y, & \dot d &= k_5 e x - (k_6+k_7)d, & \dot e &= -k_5 e x + (k_6+k_7)d,\\
\dot c &= k_2 f y - (k_3+k_4)c, & \dot f &= -k_2 f y + (k_3+k_4)c, & \dot y &= k_1x^2 - k_2 f y + k_3 c + k_7 d + k_8 x y,
\end{aligned}
$$

with conserved totals $A = x + y + c + d$ of the substrate, $B = c + f$ of phosphatase and $C = d + e$ of kinase. With no external kinase ($C = 0$, so $d = e = 0$) the system is studied on the set where $A$ and $B$ have fixed values. A hyperbolic saddle is a steady state whose linearization within that set has one eigenvalue with positive and one with negative real part.

**Theorem.** For the full mass-action system with $d = e = 0$, $C = 0$ and fixed totals $A, B$, there are parameters with three steady states, two asymptotically stable and one a hyperbolic saddle, again from a generic cusp bifurcation; for all parameters every solution converges to a steady state, so there are no periodic solutions.

## Expansion

Convergence of the full system follows from geometric singular perturbation and a monotonicity argument for the reduced flow.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3, Theorem 3. <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; the locator refers to the arXiv version.
