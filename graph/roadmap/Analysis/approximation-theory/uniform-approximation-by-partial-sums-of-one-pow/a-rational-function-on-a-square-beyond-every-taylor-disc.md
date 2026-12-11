# A rational function on a square beyond every Taylor disc

Let $K=\{x+iy:-1\le x\le 1,\ -1\le y\le 1\}$ and put

$$f(z)=\frac{1}{(z-1.1)(z+1.1)}.$$

The poles are outside $K$, so $f$ is holomorphic on a neighborhood of $K$. There is a sequence of complex polynomials $P_j(z)$ with $\sup_{z\in K}|P_j(z)-f(z)|\to0$. In contrast, for every center $a\in\mathbb C\setminus\{-1.1,1.1\}$ there is a point of $K$ at which the ordinary Taylor series of $f$ about $a$ diverges.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the approximants are polynomials in the single complex variable $z$, not polynomials in $z$ and $\bar z$.
- [Taylor Series](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-series.md): take the one-variable Taylor series in the translated coordinate at the chosen center.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): the closed square is the compact set of approximation.

## Proof depends on

- [Meromorphic Order At eval div](../../complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval-div.md): the two denominator roots are simple and the numerator never vanishes. Neither pole belongs to $K$.
- [Identity theorem for holomorphic maps](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): if a Taylor disc contained a pole, multiplying its holomorphic sum by $(z-1.1)(z+1.1)$ would give $1$ near the center and hence throughout the disc, which is impossible at the pole.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): take a sufficiently small closed disc around the center that misses both poles. There the Taylor sum agrees locally with $f$, which starts the identity-theorem argument.
- [Tail of a geometric series](../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md) and [A dominated series of holomorphic functions is holomorphic](../../complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md): if the Taylor series converged at distance $s$ from its center, its terms there would be bounded. On each smaller disc of radius $r<s$ the Taylor terms are then bounded by a constant times $(r/s)^n$, so their sum is holomorphic there.

## Expansion

Attach polynomial approximation for a compact planar set with connected spherical complement (the $S=\{\infty\}$ case of Lebl, Theorem 9.2.3, p. 212), applied to the closed square.

## Related topics

- [Runge's theorem](../runge.md): rational approximation with an arbitrary denominator nonzero on the compact set is not yet polynomial approximation.
- [Scottish Book Problem 159 has a negative answer](problem159-refuted.md): that result concerns the partial sums of one series trying to approximate a family of real functions on an interval; the square example fixes one holomorphic function and allows every Taylor center.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=208), v1.10 (November 5, 2026), §9.1, paragraph **after** Example 9.1.1, printed p. 208, for the function, the failure of a single Taylor expansion to cover the square, and the announced existence of polynomial approximants. The comparison of corner and pole distances in the description is an independent verification of the disc obstruction. Uniform polynomial approximation follows from [§9.2, Theorem 9.2.3, p. 212](https://www.jirka.org/ca/ca.pdf#page=212), taking the pole set to be the point at infinity. An explicit formula for approximants is posed as an exercise in [Exercise 9.1.1, p. 209](https://www.jirka.org/ca/ca.pdf#page=209); none is asserted here. For divergence outside the radius see [§2.3, Proposition 2.3.2, p. 42](https://www.jirka.org/ca/ca.pdf#page=42).
