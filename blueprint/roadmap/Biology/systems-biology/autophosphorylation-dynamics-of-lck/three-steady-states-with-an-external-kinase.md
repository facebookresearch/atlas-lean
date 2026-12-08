# Three steady states with an external kinase

This page asks whether the single-site autophosphorylation model can have more than one positive steady state when an external kinase is present and the phosphorylated form Y is catalytically inactive, so that Y does not phosphorylate X.

A protein has an unphosphorylated form X (concentration $x$) and a phosphorylated form Y ($y$). X phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), Y phosphorylates X ($X + Y \to 2Y$, rate $k_8$), an external kinase E (concentration $e$) phosphorylates X through a complex XE ($d$), and a phosphatase F (concentration $f$) dephosphorylates Y through a complex YF ($c$). With positive reaction constants the mass-action equations are

$$
\begin{aligned}
\dot x &= -k_1x^2 + k_4 c - k_5 e x + k_6 d - k_8 x y, & \dot d &= k_5 e x - (k_6+k_7)d, & \dot e &= -k_5 e x + (k_6+k_7)d,\\
\dot c &= k_2 f y - (k_3+k_4)c, & \dot f &= -k_2 f y + (k_3+k_4)c, & \dot y &= k_1x^2 - k_2 f y + k_3 c + k_7 d + k_8 x y,
\end{aligned}
$$

with conserved totals $A = x + y + c + d$ of the substrate, $B = c + f$ of phosphatase and $C = d + e$ of kinase. A positive steady state is a steady state at which all six concentrations are positive.

**Theorem.** With an external kinase present ($C > 0$) but without the $X + Y \to 2Y$ reaction ($k_8 = 0$), there are parameters with three positive steady states.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 4, Theorem 4. <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; the locator refers to the arXiv version.
