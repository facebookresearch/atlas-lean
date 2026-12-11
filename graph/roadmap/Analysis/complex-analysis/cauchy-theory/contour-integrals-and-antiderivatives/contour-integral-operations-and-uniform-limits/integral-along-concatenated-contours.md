# Integral along concatenated contours

A path $\gamma:[a,b]\to\mathbb C$ is piecewise smooth when it is continuous and some partition $a=c_0<c_1<\cdots<c_k=b$ makes it differentiable with continuous nonzero derivative on each $[c_{j-1},c_j]$, one-sided at the partition points. For $f$ continuous on its image, $\int_\gamma f(z)\,dz=\sum_{j=1}^{k}\int_{c_{j-1}}^{c_j}f(\gamma(t))\,\gamma'(t)\,dt$.

Let $\gamma_1$ and $\gamma_2$ be piecewise smooth paths in $\mathbb C$, with the endpoint of $\gamma_1$ equal to the starting point of $\gamma_2$. Suppose $f$ is complex-valued and continuous on their images. If $\gamma$ traverses $\gamma_1$ and then $\gamma_2$, then

$$
\int_\gamma f(z)\,dz
=\int_{\gamma_1} f(z)\,dz+\int_{\gamma_2} f(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.

## Expansion

Attach splitting an interval integral at an intermediate endpoint and translating the second parameter interval as in Proposition 4.1.8(c) (§4.1, pp. 63–64).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§4.1, Proposition 4.1.8(c), printed p. 63, and its proof on p. 64](https://matthbeck.github.io/papers/complex.pdf#page=73).
- The path and integral conventions are in [§1.4, Definition 1.4.11 and its footnote, pp. 13–14](https://matthbeck.github.io/papers/complex.pdf#page=23) and [§4.1, Definition 4.1.1, pp. 60–61](https://matthbeck.github.io/papers/complex.pdf#page=70).
- Pinned Mathlib references: [Integration over adjacent intervals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1099 "intervalIntegral.integral_add_adjacent_intervals"), [Translation of the parameter in an interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L959 "intervalIntegral.integral_comp_add_right").
