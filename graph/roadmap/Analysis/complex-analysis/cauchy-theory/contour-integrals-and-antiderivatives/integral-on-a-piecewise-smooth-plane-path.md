# Complex integral along a piecewise smooth path

Let $\gamma:[a,b]\to\mathbb C$ be a piecewise smooth path and let $f$ be complex-valued and continuous on its image. Choose a partition $a=t_0<\cdots<t_m=b$ into smooth pieces, and write $\gamma_j$ for the restriction to $[t_{j-1},t_j]$. The integral of $f$ along this parametrized path is

$$
\int_\gamma f(z)\,dz
=\sum_{j=1}^{m}\int_{t_{j-1}}^{t_j} f(\gamma_j(t))\,\gamma_j'(t)\,dt.
$$

Each integral on the right integrates the real and imaginary parts separately.

## Depends on

- [Piecewise smooth path in the complex plane](piecewise-smooth-plane-path.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Partition of an interval](../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Related topics

- [Curve Integral circle Path](../winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md): the circle specialization.
- [Line integral along a path](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/path-integral.md): a different construction for a differential with a primitive along the path.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.1, equation (4.1) and Definition 4.1.1, pp. 60–61.
- David R. Wilkins, Course 214 (second semester 2008), §4.1, p. 43 (parameter formula and its real and imaginary parts), and p. 44 (sum over the restrictions to the smooth pieces).
