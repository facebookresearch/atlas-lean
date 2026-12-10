# Ant–fungus model: interior equilibria

This page asks which equilibria the ant–fungus mutualism model of a young leaf-cutter ant colony has, and where the interior ones lie. The answer depends on how the division-of-labour parameter $a$ compares with a threshold $a_c$.

Let $A(t)$ be the biomass of worker ants and $F(t)$ that of the fungus garden at time $t$ in a young leaf-cutter ant colony. With all parameters positive,

$$
\frac{dA}{dt} = (r_a F - d_a A)\,A, \qquad
\frac{dF}{dt} = \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F,
$$

where $r_a$ is the ants' conversion of fungus, $d_a$ and $d_f$ are self-limitation rates, $r_c = c\,r_a$ is fungus consumption ($c$ the conversion rate between fungus and ants), $r_f$ the maximal fungal growth driven by ant labour, $b$ a half-saturation constant, and $a = p^2 q(1-q) \in [0,\tfrac14]$ measures the division of labour ($p$ the fraction of biomass in adult workers, $q$ the fraction of them tending the fungus). Set

$$
a_c = 4b\Big(\frac{r_c r_a + d_f d_a}{r_a r_f}\Big)^2, \qquad \bar A = \frac{r_f r_a}{2(r_c r_a + d_f d_a)} .
$$

**Proposition.** If $a < a_c$, the only equilibrium is $(0,0)$. If $a > a_c$, there are two interior equilibria $(A^{i1}, \tfrac{d_a}{r_a}A^{i1})$ and $(A^{i2}, \tfrac{d_a}{r_a}A^{i2})$ with
$$
A^{i1,i2} = \bar A \mp \sqrt{\bar A^2 - b/a}.
$$
At $a = a_c$ the two interior equilibria merge at $(\bar A, \tfrac{d_a}{r_a}\bar A)$, which is then the only interior equilibrium.

## Expansion

Interior equilibria lie on the ant nullcline $F = \tfrac{d_a}{r_a}A$. Substituting this into the fungus nullcline gives a quadratic in $A$, whose discriminant is positive iff $a > a_c$.

## Sources

- Yun Kang, Michael Makiyama, Rebecca Clark, Jennifer Fewell, "Mathematical Modeling on Obligate Mutualism: Interactions between leaf-cutter ants and their fungus garden", arXiv (2011). Section 3, Proposition 3.2. <https://doi.org/10.48550/arXiv.1102.2296>. Published version: Journal of Theoretical Biology 289 (2011), 116–127, <https://doi.org/10.1016/j.jtbi.2011.08.027>; the locator above refers to the arXiv version.
