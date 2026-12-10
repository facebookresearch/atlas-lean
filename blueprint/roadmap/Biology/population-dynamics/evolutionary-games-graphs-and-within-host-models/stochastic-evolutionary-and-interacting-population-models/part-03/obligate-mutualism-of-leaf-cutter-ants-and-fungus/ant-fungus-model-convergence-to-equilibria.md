# Ant–fungus model: convergence to equilibria

This page is about the long-term behaviour of the ant–fungus mutualism model of a young leaf-cutter ant colony. It asks whether solutions that start with non-negative biomasses can oscillate or must settle down.

Let $A(t)$ be the biomass of worker ants and $F(t)$ that of the fungus garden at time $t$ in a young leaf-cutter ant colony. With all parameters positive,

$$
\frac{dA}{dt} = (r_a F - d_a A)\,A, \qquad
\frac{dF}{dt} = \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F,
$$

where $r_a$ is the ants' conversion of fungus, $d_a$ and $d_f$ are self-limitation rates, $r_c = c\,r_a$ is fungus consumption ($c$ the conversion rate between fungus and ants), $r_f$ the maximal fungal growth driven by ant labour, $b$ a half-saturation constant, and $a = p^2 q(1-q) \in [0,\tfrac14]$ measures the division of labour ($p$ the fraction of biomass in adult workers, $q$ the fraction of them tending the fungus). The positive quadrant is the closed set $[0,\infty)^2$ of the $(A,F)$-plane. An equilibrium is a point where $dA/dt$ and $dF/dt$ both vanish.

**Proposition.** In the positive quadrant there are no periodic orbits, and every trajectory converges to an equilibrium.

## Expansion

The Dulac function $1/(AF)$ rules out closed orbits, so by Poincaré–Bendixson all bounded trajectories converge to equilibria.

## Sources

- Yun Kang, Michael Makiyama, Rebecca Clark, Jennifer Fewell, "Mathematical Modeling on Obligate Mutualism: Interactions between leaf-cutter ants and their fungus garden", arXiv (2011). Section 3, Proposition 3.1. <https://doi.org/10.48550/arXiv.1102.2296>. Published version: Journal of Theoretical Biology 289 (2011), 116–127, <https://doi.org/10.1016/j.jtbi.2011.08.027>; the locator above refers to the arXiv version.
