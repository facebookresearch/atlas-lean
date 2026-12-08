# Bistability of the reduced single-site equation

This page asks how many steady states, and of which stability, the one-dimensional Michaelis–Menten reduction of a model of autophosphorylation in trans at a single phosphorylation site can have when no external kinase is present.

A protein has an unphosphorylated form X (concentration $x$) and a phosphorylated form Y ($y$). X phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), Y phosphorylates X ($X + Y \to 2Y$, rate $k_8$), an external kinase E (concentration $e$) phosphorylates X through a complex XE ($d$), and a phosphatase F (concentration $f$) dephosphorylates Y through a complex YF ($c$). With positive reaction constants $k_1,\dots,k_8$ the mass-action equations are

$$
\begin{aligned}
\dot x &= -k_1x^2 + k_4 c - k_5 e x + k_6 d - k_8 x y, & \dot d &= k_5 e x - (k_6+k_7)d, & \dot e &= -k_5 e x + (k_6+k_7)d,\\
\dot c &= k_2 f y - (k_3+k_4)c, & \dot f &= -k_2 f y + (k_3+k_4)c, & \dot y &= k_1x^2 - k_2 f y + k_3 c + k_7 d + k_8 x y,
\end{aligned}
$$

with conserved totals $A = x + y + c + d$ of the substrate, $B = c + f$ of phosphatase and $C = d + e$ of kinase. With no external kinase ($C = 0$) and the Michaelis–Menten reduction for the phosphatase ($K_{M1} = (k_3+k_4)/k_2$), in which the enzyme and complex concentrations are small and $A = x + y$ is conserved, the dynamics reduce to the scalar equation

$$
y' = k_1(A-y)^2 + k_8(A-y)\,y - \frac{B k_4\, y}{K_{M1} + y},
$$

where the prime is the derivative with respect to the rescaled time. A steady state of this equation is hyperbolic when the derivative of its right-hand side with respect to $y$ is not zero there.

**Theorem.** Let $\alpha = k_8/k_1$. If $\alpha > 2$, $A^2 k_1 < B k_4$, $k_8$ is sufficiently large and $K_{M1}$ sufficiently small (other parameters fixed), the scalar equation has three hyperbolic steady states, two asymptotically stable and one unstable.

## Expansion

Positive steady states of the scalar equation are roots in $(0,A)$ of a cubic $p_3(y)$ obtained by clearing the denominator. The conditions $\alpha > 2$ and $A^2k_1 < Bk_4$ make the autocatalytic term strong enough and the phosphatase saturable enough for the sign pattern needed by three positive roots.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3, Theorem 1. <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; the locator refers to the arXiv version.
