# Vanishing derivatives of fixed order force a distribution to be polynomial

Let $n\ge1$ and $m\ge0$ be integers. Let $T$ be a continuous complex-linear functional on $C_c^\infty(\mathbb R^n;\mathbb C)$ with its usual test-function topology. Suppose that $\partial^\alpha T=0$ for every multi-index $\alpha\in\mathbb N_0^n$ of total order $|\alpha|=\sum_j\alpha_j=m$, where

$$
 \langle\partial^\alpha T,\varphi\rangle=(-1)^{|\alpha|}\langle T,\partial^\alpha\varphi\rangle.
$$

If $m\ge1$, there is a complex polynomial $p$ in $n$ real variables of total degree at most $m-1$ such that

$$
 \langle T,\varphi\rangle=\int_{\mathbb R^n}p(x)\varphi(x)\,dx
 \qquad\text{for every }\varphi\in C_c^\infty(\mathbb R^n;\mathbb C).
$$

The degree bound means that every nonzero monomial term of $p$ has total exponent at most $m-1$. For $m=0$ the hypothesis says $T=0$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the real and imaginary parts of a complex test are smooth and compactly supported.
- [Mixed Partial](../../spaces-of-test-functions/mixed-partial.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Multi-index monomial](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)

## Proof depends on

- [A distribution with one zero partial derivative factors through coordinate integration](factorization-through-integration-along-one-coordinate.md): subtract a polynomial primitive in the last coordinate; the remainder factors through integration in that coordinate.
- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the last-coordinate derivative of the integral recovers the polynomial integrand.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): partial derivatives in the remaining variables pass through the coordinate integral of a test.

## Expansion

Attach the compatibility of classical and distributional derivatives in Driver’s Example 34.9, p. 728, and the degree bound for a coordinate primitive used in the induction in Corollary 34.16, pp. 731–732.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=744), UC San Diego lecture notes, June 9, 2003, §34.2, Corollary 34.16 and its induction on dimension and order, pp. 731–732; Definition 34.8, p. 728 (distributional derivatives), and Example 34.5, p. 726 (distribution of a function).

## Related topics

- [A function with vanishing weak third derivative on $(0,1)$ is a.e. a polynomial of degree at most $2$ on $[0,1]$](../ae-eq-quadratic-of-integral-mul-iterated.md): the order-three conclusion for an integrable real function tested on the unit interval.
