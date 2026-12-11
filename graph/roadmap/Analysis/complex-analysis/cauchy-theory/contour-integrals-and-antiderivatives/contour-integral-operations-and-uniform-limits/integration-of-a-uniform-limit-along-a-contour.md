# Integration of a uniform limit along a contour

Let $G\subseteq\mathbb C$ and let $f_n:G\to\mathbb C$ be continuous for every $n\ge1$. Suppose $f_n$ converges uniformly on $G$ to $f:G\to\mathbb C$. For every piecewise smooth path $\gamma$ with image in $G$,

$$
\lim_{n\to\infty}\int_\gamma f_n(z)\,dz=\int_\gamma f(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Curve integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L125 "curveIntegral"): for a scalar integrand $h$, the one-form sends a tangent vector $v$ at $z$ to $h(z)v$.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.
- [Uniform convergence on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformConvergence.lean#L90 "TendstoUniformlyOn"): for every $\varepsilon>0$ a single index works at every point of $G$.

## Proof depends on

- [Complex linearity of contour integration](complex-linearity-of-contour-integration.md): the difference of two contour integrals is the integral of the difference.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): continuity of the limiting integrand on $G$.
- [ML estimate for contour integrals](../norm-contour-integral-le.md): a bound on a single smooth piece; the proof uses the length estimate for the entire piecewise smooth path.

## Expansion

Attach the piecewise smooth path estimate in terms of arc length from Proposition 4.1.8(d) (§4.1, pp. 63–64), used in the proof of Proposition 7.3.6 (§7.3, p. 110).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§7.3, Proposition 7.3.6, printed pp. 109–110](https://matthbeck.github.io/papers/complex.pdf#page=119); [§4.1, Proposition 4.1.8(a),(d), pp. 63–64](https://matthbeck.github.io/papers/complex.pdf#page=73).
- The path and integral conventions are in [§1.4, Definition 1.4.11 and its footnote, pp. 13–14](https://matthbeck.github.io/papers/complex.pdf#page=23) and [§4.1, Definition 4.1.1, pp. 60–61](https://matthbeck.github.io/papers/complex.pdf#page=70).
