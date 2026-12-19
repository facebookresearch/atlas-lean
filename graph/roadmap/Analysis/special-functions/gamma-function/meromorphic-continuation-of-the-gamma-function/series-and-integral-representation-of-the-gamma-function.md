# A series and integral representation of the gamma function

For $x>0$, take $x^{s-1}=\exp((s-1)\log x)$ with the real logarithm. The meromorphic continuation of Euler’s integral from the half-plane $\operatorname{Re}s>0$ is the sum of the following two terms:

$$
\Gamma(s)=\sum_{n=0}^\infty\frac{(-1)^n}{n!\,(s+n)}+\int_1^\infty e^{-x}x^{s-1}\,dx.
$$

This is an identity of meromorphic functions on the plane: it agrees with $\int_0^\infty e^{-x}x^{s-1}\,dx$ on the right half-plane, and the displayed equality is between finite values for $s\notin\{0,-1,-2,\ldots\}$. At an excluded point the identity concerns the functions on a punctured neighborhood, not a value obtained by dividing by zero.

## Depends on

- [Real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the logarithm used for powers of positive real integration variables.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the truncated integrals are taken over oriented real intervals.
- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md): both sides define meromorphic functions on the plane.

## Proof depends on

- [The upper tail of the gamma integral is entire](entire-upper-tail-of-the-gamma-integral.md): the unexpanded tail is holomorphic for all parameters.
- [Series for the gamma integral from zero to one](series-for-the-gamma-integral-from-zero-to-one.md): the lower part of Euler’s integral gives the displayed series on the right half-plane.
- [A dominated series of holomorphic functions is holomorphic](../../../complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md): locally away from the displayed poles the factorial denominators permit uniform summable bounds.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): agreement on the right half-plane determines the continuation on the connected complement of the nonpositive integers.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=43), MAT 205A, revision of May 14, 2020, §14, Theorem 31(4)–(5), printed p. 40; the splitting and continuation argument is on p. 42.
