# Integral along concatenated contours

Let $\gamma_1$ and $\gamma_2$ be piecewise smooth paths in $\mathbb C$, with the endpoint of $\gamma_1$ equal to the starting point of $\gamma_2$. Suppose $f$ is complex-valued and continuous on their images. If $\gamma$ traverses $\gamma_1$ and then $\gamma_2$, then

$$
\int_\gamma f(z)\,dz
=\int_{\gamma_1} f(z)\,dz+\int_{\gamma_2} f(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Curve integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L125 "curveIntegral"): for a scalar integrand $h$, the one-form sends a tangent vector $v$ at $z$ to $h(z)v$.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.
- [Concatenation of paths](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Path.lean#L277 "Path.trans"): the endpoint of the first path is the starting point of the second.

## Proof depends on

- [Integration over adjacent intervals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1099 "intervalIntegral.integral_add_adjacent_intervals"): split the parameter interval where the paths meet.
- [Translation of the parameter in an interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L959 "intervalIntegral.integral_comp_add_right"): translate the parameter on the second part back to its original interval.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§4.1, Proposition 4.1.8(c), printed p. 63, and its proof on p. 64](https://matthbeck.github.io/papers/complex.pdf#page=73).
- The path and integral conventions are in [§1.4, Definition 1.4.11 and its footnote, pp. 13–14](https://matthbeck.github.io/papers/complex.pdf#page=23) and [§4.1, Definition 4.1.1, pp. 60–61](https://matthbeck.github.io/papers/complex.pdf#page=70).
