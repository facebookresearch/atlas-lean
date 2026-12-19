# Integral along a reversed contour

A path $\gamma:[a,b]\to\mathbb C$ is piecewise smooth when it is continuous and some partition $a=c_0<c_1<\cdots<c_k=b$ makes it differentiable with continuous nonzero derivative on each $[c_{j-1},c_j]$, one-sided at the partition points. For $f$ continuous on its image, $\int_\gamma f(z)\,dz=\sum_{j=1}^{k}\int_{c_{j-1}}^{c_j}f(\gamma(t))\,\gamma'(t)\,dt$.

Let $\gamma:[a,b]\to\mathbb C$ be a piecewise smooth path and let $f$ be complex-valued and continuous on its image. The reversed path is $\eta(t)=\gamma(a+b-t)$ on the same interval. Its integral satisfies

$$
\int_\eta f(z)\,dz=-\int_\gamma f(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.
- [Reverse of a path](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/inverse-path.md): the affine normalization of the parameter interval gives the usual reversal on the unit interval.

## Expansion

Link Lebl's decreasing change of parameter for a smooth path (§3.1.2, immediately before Proposition 3.1.5, p. 55).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=52), v1.10, §3.1, Definitions 3.1.1 and 3.1.3, pp. 52–53, for regular piecewise-$C^1$ paths and the sum of parameter integrals over their pieces.
- Juan Carlos Ponce Campuzano, *Complex Analysis: A Visual and Interactive Introduction*, English web edition (site version released in 2024), [“Complex Integration,” “Properties”](https://complex-analysis.com/content/complex_integration.html#section4), the orientation-reversal identity following Figure 3.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1.2, decreasing change of parameter immediately before Proposition 3.1.5, p. 55.
- See also: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.1, Proposition 4.1.8(b), printed p. 63; §1.4, Definition 1.4.11 and its footnote, pp. 13–14; §4.1, Definition 4.1.1, pp. 60–61. (not read; unverified)
