# Ant–fungus model: two attractors above threshold

This page asks where trajectories of the ant–fungus mutualism model can end up when the division-of-labour parameter $a$ exceeds the threshold $a_c$, and which outcome large founding ant and fungus biomasses lead to.

Let $A(t)$ be the biomass of worker ants and $F(t)$ that of the fungus garden at time $t$ in a young leaf-cutter ant colony. With all parameters positive,

$$
\frac{dA}{dt} = (r_a F - d_a A)\,A, \qquad
\frac{dF}{dt} = \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F,
$$

where $r_a$ is the ants' conversion of fungus, $d_a$ and $d_f$ are self-limitation rates, $r_c = c\,r_a$ is fungus consumption ($c$ the conversion rate between fungus and ants), $r_f$ the maximal fungal growth driven by ant labour, $b$ a half-saturation constant, and $a = p^2 q(1-q) \in [0,\tfrac14]$ measures the division of labour ($p$ the fraction of biomass in adult workers, $q$ the fraction of them tending the fungus). Set

$$
a_c = 4b\Big(\frac{r_c r_a + d_f d_a}{r_a r_f}\Big)^2, \qquad \bar A = \frac{r_f r_a}{2(r_c r_a + d_f d_a)} .
$$

For $a > a_c$, write

$$
A^{i2} = \bar A + \sqrt{\bar A^2 - b/a}, \qquad F^{i2} = \tfrac{d_a}{r_a}A^{i2},
$$

so that $(A^{i2},F^{i2})$ is the upper interior equilibrium. An attractor is an equilibrium to which every trajectory starting near it converges.

**Theorem.** If $a > a_c$, the system has exactly the two attractors $(0,0)$ and $(A^{i2},F^{i2})$, and sufficiently large initial conditions converge to $(A^{i2},F^{i2})$.

## Sources

- Yun Kang, Michael Makiyama, Rebecca Clark, Jennifer Fewell, "Mathematical Modeling on Obligate Mutualism: Interactions between leaf-cutter ants and their fungus garden", arXiv (2011). Section 3, Corollary 3.1. <https://doi.org/10.48550/arXiv.1102.2296>. Published version: Journal of Theoretical Biology 289 (2011), 116–127, <https://doi.org/10.1016/j.jtbi.2011.08.027>; the locator above refers to the arXiv version.
