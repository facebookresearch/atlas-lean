# Hexagonal-lattice resonant-triad amplitude equations

Fix real parameters $\mu$ (unfolding parameter), $\gamma$ (quadratic resonance coefficient), $g_1$ (self-saturation) and $g_2$ (cross-saturation). The **hexagonal-lattice resonant-triad amplitude equations** are the system of complex ODEs for the mode amplitudes $A_1, A_2, A_3 \in \mathbb{C}$ given by the vector field $F$ on $\mathbb{C}^3$ with

$$\dot{A}_1 = \mu A_1 + \gamma \bar{A}_2 \bar{A}_3 - \bigl(g_1 |A_1|^2 + g_2 (|A_2|^2 + |A_3|^2)\bigr) A_1,$$

$$\dot{A}_2 = \mu A_2 + \gamma \bar{A}_3 \bar{A}_1 - \bigl(g_1 |A_2|^2 + g_2 (|A_3|^2 + |A_1|^2)\bigr) A_2,$$

$$\dot{A}_3 = \mu A_3 + \gamma \bar{A}_1 \bar{A}_2 - \bigl(g_1 |A_3|^2 + g_2 (|A_1|^2 + |A_2|^2)\bigr) A_3,$$

that is, $F(A)_j = \mu A_j + \gamma \bar A_{j+1} \bar A_{j+2} - \bigl(g_1 |A_j|^2 + g_2(|A_{j+1}|^2 + |A_{j+2}|^2)\bigr) A_j$ with indices taken modulo $3$.

## Remarks

Cross and Hohenberg, Eqs. (4.30), (4.39)–(4.40), discuss a resonant triad with unit self coefficient and the opposite sign convention for $\gamma$.

## Related topics

- [Rotation](rotation.md), [Reflection](reflection.md) and [Phase action](phase-action.md): actions on amplitude triples defined in the same Lean module.

## Sources

- M. C. Cross and P. C. Hohenberg, "Pattern formation outside of equilibrium", *Reviews of Modern Physics* 65(3) (1993), 851–1112, Sec. IV.A.1.a(iii), "Superposition of plane-wave solutions: Squares and hexagons", pp. 877–878, Eqs. (4.30), (4.39) and (4.40). <https://doi.org/10.1103/RevModPhys.65.851>
- R. Hoyle, *Pattern Formation: An Introduction to Methods*, Cambridge University Press (2006), Ch. 5, §5.5. <https://doi.org/10.1017/cbo9780511616051>
