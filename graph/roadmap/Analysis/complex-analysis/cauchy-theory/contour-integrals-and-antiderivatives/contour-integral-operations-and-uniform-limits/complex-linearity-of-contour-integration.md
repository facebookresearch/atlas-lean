# Complex linearity of contour integration

A path $\gamma:[a,b]\to\mathbb C$ is piecewise smooth when it is continuous and some partition $a=c_0<c_1<\cdots<c_k=b$ makes it differentiable with continuous nonzero derivative on each $[c_{j-1},c_j]$, one-sided at the partition points. For $f$ continuous on its image, $\int_\gamma f(z)\,dz=\sum_{j=1}^{k}\int_{c_{j-1}}^{c_j}f(\gamma(t))\,\gamma'(t)\,dt$.

Let $\gamma$ be a piecewise smooth path in $\mathbb C$, and let $f$ and $g$ be complex-valued functions continuous on its image. For every $c\in\mathbb C$,

$$
\int_\gamma (f(z)+c\,g(z))\,dz
=\int_\gamma f(z)\,dz+c\int_\gamma g(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): apply additivity with Lebesgue measure restricted to each parameter interval.
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): factor out the complex scalar on each interval.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.1, Proposition 4.1.8(a), printed p. 63; Appendix A, Theorem A.0.4, p. 157; §1.4, Definition 1.4.11 and its footnote, pp. 13–14; §4.1, Definition 4.1.1, pp. 60–61.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1, Definitions 3.1.1 and 3.1.3 and the paragraph after Definition 3.1.3, pp. 52–53 (regularity on each closed piece and the parameter integral over the pieces); summing over joined paths is posed as an exercise in Exercise 3.1.11, p. 59.
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, §5, Proposition 1(a), p. 15 (complex linearity in the integrand).
- Pinned Mathlib references: [Additivity of the interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L781 "intervalIntegral.integral_add"), [Constant scalar multiples in an interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L804 "intervalIntegral.integral_smul").
