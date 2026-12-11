# Termwise integration of a uniformly convergent series along a contour

Let $f_k:G\to\mathbb C$, $k\ge1$, be continuous on $G\subseteq\mathbb C$. Suppose their series has sum $F$ on $G$, with its partial sums converging uniformly there. If $\gamma$ is a piecewise smooth path with image in $G$, then the series of contour integrals converges in its given order and

$$
\int_\gamma F(z)\,dz=\sum_{k=1}^{\infty}\int_\gamma f_k(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Curve integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L125 "curveIntegral"): for a scalar integrand $h$, the one-form sends a tangent vector $v$ at $z$ to $h(z)v$.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.
- [Uniform convergence on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformConvergence.lean#L90 "TendstoUniformlyOn"): for every $\varepsilon>0$ a single index works at every point of $G$.

## Proof depends on

- [Complex linearity of contour integration](complex-linearity-of-contour-integration.md): the integral of each finite partial sum is the sum of its integrals.
- [Integration of a uniform limit along a contour](integration-of-a-uniform-limit-along-a-contour.md): pass to the limit of the partial sums on the same path.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§7.3, series consequence immediately following Proposition 7.3.6, printed p. 110](https://matthbeck.github.io/papers/complex.pdf#page=120); [Definition 7.3.1, p. 108](https://matthbeck.github.io/papers/complex.pdf#page=118).
- The path and integral conventions are in [§1.4, Definition 1.4.11 and its footnote, pp. 13–14](https://matthbeck.github.io/papers/complex.pdf#page=23) and [§4.1, Definition 4.1.1, pp. 60–61](https://matthbeck.github.io/papers/complex.pdf#page=70).
