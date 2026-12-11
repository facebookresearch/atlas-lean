# Closed-path integrals of entire functions

Let $f:\mathbb C\to\mathbb C$ be entire and let $\gamma:[a,b]\to\mathbb C$ be a path with $\gamma(a)=\gamma(b)$. Suppose $a=t_0<\cdots<t_n=b$ divides the path into smooth pieces: on each open subinterval $\gamma'$ is continuous and nonzero, with finite one-sided limits at its two ends. Then the contour integral along $\gamma$ vanishes:

$$
\int_\gamma f(z)\,dz
=\sum_{j=1}^{n}\int_{t_{j-1}}^{t_j} f(\gamma(t))\,\gamma'(t)\,dt
=0.
$$

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Partition of an interval](../../../real-functions/integration/riemann-integral/partition.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md): the contraction is a homotopy through closed paths.

## Expansion

Link the vanishing theorem for integrals along contractible paths (§4.3, Corollary 4.3.8, p. 70) and the contractibility of every closed path in the plane (§4.5, Exercise 4.5.25(a), p. 78).

## Related topics

- [Cauchy's theorem for a curve minus small circles](../../cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), ed. 1.6 (August 2025), §4.3, Corollary 4.3.10, p. 71, and its justification on p. 70 (Corollary 4.3.8, with the contractibility of closed paths posed as an exercise in §4.5, Exercise 4.5.25(a), p. 78). For the path and integral conventions, see §1.4, Definition 1.4.11 and its footnote, pp. 13–14, and §4.1, Definition 4.1.1, pp. 60–61.
