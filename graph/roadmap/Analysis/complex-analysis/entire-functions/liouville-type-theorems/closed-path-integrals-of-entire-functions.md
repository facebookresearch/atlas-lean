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
- [Partition of an interval](../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md): the contraction is a homotopy through closed paths.

## Expansion

Link the winding-number form of Cauchy's theorem (Wilkins, Course 214, Theorem 6.11, p. 64) and the contractibility of every closed path in the plane (Lebl, Example 4.5.11, p. 113).

- Let $f$ be holomorphic on an open set $U \subseteq \mathbb C$, and let $\gamma : [a, b] \to U$ be a loop cut by finitely many times into regular pieces: on each closed piece, both endpoints included, the restriction of $\gamma$ is continuously differentiable with nowhere-zero derivative, one-sided at the two ends. Suppose $\gamma$ can be contracted in $U$ through loops, that is, some continuous $H : [a, b] \times [0, 1] \to U$ has $H(t, 0) = \gamma(t)$ for every $t$, $H(a, s) = H(b, s)$ for every $s$, and $H(\cdot, 1)$ constant. Show that $\int_\gamma f(z)\,dz = 0$ (Lebl, 2026, Definition 3.1.1, p. 52; §4.5, Theorem 4.5.8, p. 112).
- Prove that every continuous closed path $\gamma : [a, b] \to \mathbb C$ is homotopic in $\mathbb C$ to a constant, by the homotopy $H(t, s) = (1 - s)\gamma(t)$ (Lebl, 2026, §4.5, Example 4.5.11 with Example 4.5.2, pp. 109 and 113).

## Related topics

- [Cauchy's theorem for a curve minus small circles](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §4.3, Corollary 4.3.10, p. 71, and Corollary 4.3.8, p. 70; §4.5, Exercise 4.5.25(a), p. 78; §1.4, Definition 1.4.11 and footnote, pp. 13–14; §4.1, Definition 4.1.1, pp. 60–61.
- David R. Wilkins, Course 214 (second semester 2008), [*Path Integrals in the Complex Plane*](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S4_0708.pdf), §4.1, pp. 43–44 (parametrized integral and sum over the pieces, with no nonzero endpoint-speed requirement); [*Cauchy’s Theorem*](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S6_0708.pdf), §6.6, Theorem 6.11, p. 64 (vanishing of the sum of integrals of a holomorphic function over closed piecewise $C^1$ paths whose total winding number vanishes outside its open set of definition).
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), v1.10, Theorem 4.5.8, p. 112 (vanishing of the integral of a holomorphic function on a closed path contractible in its domain, under the regularity convention of Definition 3.1.1, p. 52); Example 4.5.11, p. 113 (contraction of every closed path in the plane).
