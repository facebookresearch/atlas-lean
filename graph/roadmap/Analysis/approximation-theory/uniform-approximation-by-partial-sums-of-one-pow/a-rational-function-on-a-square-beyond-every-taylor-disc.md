# A rational function on a square beyond every Taylor disc

Let $K=\{x+iy:-1\le x\le 1,\ -1\le y\le 1\}$ and put

$$f(z)=\frac{1}{(z-1.1)(z+1.1)}.$$

This function is holomorphic on an open neighborhood of $K$. There are complex polynomials in $z$ that converge uniformly to $f$ on $K$, but no Taylor series of $f$ about a single point of its domain converges at every point of $K$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the approximating sequence consists of polynomials in one variable over $\mathbb C$; uniform convergence means that $\sup_{z\in K}|P_n(z)-f(z)|$ tends to zero.
- [Taylor Series](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-series.md): take the one-variable Taylor series in the translated coordinate at the chosen center.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): the closed square is the compact set of approximation.

## Proof depends on

- [Meromorphic Order At eval div](../../complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval-div.md): the two denominator roots are simple and the numerator never vanishes. Neither pole belongs to $K$.
- [Identity theorem for holomorphic maps](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): if a Taylor disc contained a pole, multiplying its holomorphic sum by $(z-1.1)(z+1.1)$ would give $1$ near the center and hence throughout the disc, which is impossible at the pole.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): on a disc of holomorphy the Taylor series represents its function. Here some corner lies strictly farther from any proposed center than its nearer pole, so failure is outside the convergence radius, not an assertion about convergence on the boundary circle.

## Expansion

Attach the compact Runge theorem with prescribed poles (Theorem 9.2.3, p. 212): infinity alone meets every component of the spherical complement of the square, so the approximants have no finite poles.

## Related topics

- [Runge's theorem](../runge.md): rational approximation with an arbitrary denominator nonzero on the compact set is not yet polynomial approximation.
- [Scottish Book Problem 159 has a negative answer](problem159-refuted.md): that result concerns the partial sums of one series trying to approximate a family of real functions on an interval; the square example fixes one holomorphic function and allows every Taylor center.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=208), v1.10 (November 5, 2026), §9.1, paragraph **after** Example 9.1.1, printed p. 208, for the function and the failure of every Taylor disc. Uniform polynomial approximation follows from [§9.2, Theorem 9.2.3, p. 212](https://www.jirka.org/ca/ca.pdf#page=212), taking the pole set to be the point at infinity. An explicit formula for approximants is posed as an exercise in [Exercise 9.1.1, p. 209](https://www.jirka.org/ca/ca.pdf#page=209); none is asserted here. For divergence outside the radius see [§2.3, Proposition 2.3.2, p. 42](https://www.jirka.org/ca/ca.pdf#page=42).
