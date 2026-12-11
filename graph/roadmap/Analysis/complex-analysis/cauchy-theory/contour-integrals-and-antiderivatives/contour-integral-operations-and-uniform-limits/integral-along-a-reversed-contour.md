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
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.
- [Reverse of a path](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/inverse-path.md): the affine normalization of the parameter interval gives the usual reversal on the unit interval.

## Expansion

Attach the reflection substitution $s=a+b-t$ for the parameter integral on each smooth piece used in Proposition 4.1.8(b) (§4.1, p. 63).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§4.1, Proposition 4.1.8(b) and its change of parameter, printed p. 63](https://matthbeck.github.io/papers/complex.pdf#page=73).
- The path and integral conventions are in [§1.4, Definition 1.4.11 and its footnote, pp. 13–14](https://matthbeck.github.io/papers/complex.pdf#page=23) and [§4.1, Definition 4.1.1, pp. 60–61](https://matthbeck.github.io/papers/complex.pdf#page=70).
- Pinned Mathlib references: [Reflection in the parameter of an interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1059 "intervalIntegral.integral_comp_sub_left"), [Reversing the endpoints of an interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L691 "intervalIntegral.integral_symm").
