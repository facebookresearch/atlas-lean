# Cusp bifurcation of the reduced scalar equation

This page asks how the three steady states of the reduced single-site autophosphorylation equation without external kinase come into being as the parameters change, by looking at parameter values where these steady states merge into one.

A protein has an unphosphorylated form X (concentration $x$) and a phosphorylated form Y ($y$). X phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), Y phosphorylates X ($X + Y \to 2Y$, rate $k_8$), and a phosphatase F of total concentration $B$ dephosphorylates Y through a complex YF, with binding constant $k_2$, unbinding constant $k_3$ and catalytic constant $k_4$; there is no external kinase. All reaction constants are positive. With the Michaelis–Menten reduction for the phosphatase ($K_{M1} = (k_3+k_4)/k_2$), in which the enzyme and complex concentrations are small and the total substrate $A = x + y$ is conserved, the dynamics reduce to the scalar equation

$$
y' = k_1(A-y)^2 + k_8(A-y)\,y - \frac{B k_4\, y}{K_{M1} + y},
$$

where the prime is the derivative with respect to the rescaled time. A steady state of this equation is hyperbolic when the derivative of its right-hand side with respect to $y$ is not zero there. Let $\alpha = k_8/k_1$. Positive steady states of the scalar equation are the roots in $(0,A)$ of the cubic

$$
p_3(y) = -(\alpha-1)y^3 + \big[-K_{M1}(\alpha-1)+A(\alpha-2)\big]y^2 + \big[K_{M1}A(\alpha-2)+A^2-Bk_1^{-1}k_4\big]y + K_{M1}A^2.
$$

Steady states arise in a generic cusp bifurcation when there are parameter values at which $p_3$ has a triple root in $(0,A)$, and two parameters $(\beta_1,\beta_2)$ can be chosen near these values so that, after translating $y$ to put the triple root at $0$, the cubic is a nonzero constant multiple of $y^3 + \beta_2 y + \beta_1$, the normal form of a cusp bifurcation in the sense of Kuznetsov.

**Theorem.** Suppose that $\alpha > 2$, $A^2 k_1 < B k_4$, $k_8$ is sufficiently large and $K_{M1}$ sufficiently small, as in [Bistability of the reduced single-site equation](bistability-of-the-reduced-single-site-equation.md), so that the scalar equation has three hyperbolic steady states, two asymptotically stable and one unstable; they arise in a generic cusp bifurcation.

## Expansion

A cubic $ay^3 + by^2 + cy + d$ has a triple root iff $b^3 = 27a^2 d$ and $c^3 = 27ad^2$; choosing parameters at a triple root and checking the nondegeneracy conditions gives a generic cusp, from which three roots unfold.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3, Theorem 2. <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; the locator refers to the arXiv version.
