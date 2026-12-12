# Approximating the reciprocal on the unit circle

For every complex polynomial $P$ there is a point $z$ on the unit circle such that

$$\left|P(z)-\frac{1}{z}\right|\ge 1.$$

The bound is sharp: the zero polynomial has error exactly one everywhere on the circle. In particular, polynomials in $z$ cannot converge uniformly to $1/z$ on the circle, even though $1/z$ is holomorphic on a neighborhood of it.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the approximants are polynomials in $z$ with complex coefficients and nonnegative integer powers.
- [Unit circle in the plane](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md): the error is tested only at points with $|z|=1$, where the reciprocal is defined.

## Proof depends on

- [Rouché's theorem on a disc](rouche-closed-ball.md): suppose the error were strictly less than one at every point of the circle. There $|zP(z)-1|=|P(z)-1/z|<1$. Compare the constant function $1$ to the polynomial $zP(z)$: their difference has modulus strictly less than that of $1$ on the boundary. Both functions are holomorphic on the closed disc and its neighborhood, so they have the same number of zeros in the open disc. But $1$ has none and $zP(z)$ vanishes at $0$. The contradiction gives the claimed point. For $P=0$ the boundary error is $|1/z|=1$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=209), v1.10 (November 5, 2026), §9.1. The lower bound is posed as an exercise in Exercise 9.1.2, printed p. 209. The preceding paragraph notes the failure of polynomial approximation and suggests Rouché’s theorem; see Corollary 5.4.3, p. 139. Sharpness follows by taking the zero polynomial.
