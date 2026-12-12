# Hexagonal-lattice resonant-triad amplitude equations

Fix real parameters $\mu$ (unfolding parameter), $\gamma$ (quadratic resonance coefficient), $g_1$ (self-saturation) and $g_2$ (cross-saturation). The **hexagonal-lattice resonant-triad amplitude equations** are the system of complex ODEs for the mode amplitudes $A_1, A_2, A_3 \in \mathbb{C}$ given by the vector field $F$ on $\mathbb{C}^3$ with

$$\dot{A}_1 = \mu A_1 + \gamma \bar{A}_2 \bar{A}_3 - \bigl(g_1 |A_1|^2 + g_2 (|A_2|^2 + |A_3|^2)\bigr) A_1,$$

$$\dot{A}_2 = \mu A_2 + \gamma \bar{A}_3 \bar{A}_1 - \bigl(g_1 |A_2|^2 + g_2 (|A_3|^2 + |A_1|^2)\bigr) A_2,$$

$$\dot{A}_3 = \mu A_3 + \gamma \bar{A}_1 \bar{A}_2 - \bigl(g_1 |A_3|^2 + g_2 (|A_1|^2 + |A_2|^2)\bigr) A_3,$$

that is, $F(A)_j = \mu A_j + \gamma \bar A_{j+1} \bar A_{j+2} - \bigl(g_1 |A_j|^2 + g_2(|A_{j+1}|^2 + |A_{j+2}|^2)\bigr) A_j$ with indices taken modulo $3$.

## Remarks

The source's claims beyond the statement above. Cross and Hohenberg consider superpositions of $n$ sets of rolls, "$U = U_0 \big[\sum_{i=1}^{n} A_i(x, y, t)\, e^{i \mathbf{q}_i \cdot \mathbf{x}} + \text{c.c.}\big] + O(\epsilon)$, (4.30) with $|\mathbf{q}_i| = q_0$", and write: "A particularly interesting case is that of three wave vectors mutually at an angle of $2\pi/3$. Then, since $\mathbf{q}_1 + \mathbf{q}_2 + \mathbf{q}_3 = 0$, (4.39) an additional quadratic nonlinearity occurs and the amplitude equation in the absence of spatial variation becomes (see, e.g., Ciliberto et al., 1990) $\partial_t A_1 = \epsilon A_1 - \gamma A_2^* A_3^* - [|A_1|^2 + g_1(|A_2|^2 + |A_3|^2)] A_1$, (4.40) with $g_1 = \mathcal{G}(2\pi/3)$, and similar equations for $A_2$ and $A_3$." (p. 878). This is the system above with $\mu = \epsilon$, self-saturation $1$, cross-saturation $\mathcal{G}(2\pi/3)$ and the opposite sign of $\gamma$. They compare "rolls $A_1 = A_R$, $A_2 = 0$" (p. 878) with "The hexagon solution $A_1 = A_2 = A_3 = A_H$" (p. 878).

The same Lean module also defines stripes, `IsStripe` (one amplitude nonzero, the other two zero), and hexagons, `IsHexagon` (three amplitudes of a common positive modulus $R$ with $\arg(A_1 A_2 A_3) \in \{0, \pi\}$), and the [rotation](rotation.md), [reflection](reflection.md) and [phase action](phase-action.md) on amplitude triples.

## Sources

- M. C. Cross and P. C. Hohenberg, "Pattern formation outside of equilibrium", *Reviews of Modern Physics* 65(3) (1993), 851–1112, Sec. IV.A.1.a(iii), "Superposition of plane-wave solutions: Squares and hexagons", pp. 877–878, Eqs. (4.30), (4.39) and (4.40). <https://doi.org/10.1103/RevModPhys.65.851>
- R. Hoyle, *Pattern Formation: An Introduction to Methods*, Cambridge University Press (2006), Ch. 5, §5.5. <https://doi.org/10.1017/cbo9780511616051>
