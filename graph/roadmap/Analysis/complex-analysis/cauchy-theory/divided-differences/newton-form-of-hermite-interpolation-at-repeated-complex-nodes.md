# Newton form and symmetry of Hermite interpolation at complex nodes with repetitions

Let $U\subseteq\mathbb C$ be open, let $f:U\to\mathbb C$ be complex differentiable at every point of $U$, and let $z_1,\dots,z_m\in U$ with $m\ge1$, repetitions allowed. For $1\le j\le m$ let $P_j$ be the unique polynomial of degree less than $j$ that interpolates $f$ at $z_1,\dots,z_j$ in the Hermite sense, and let $c_j$ be the coefficient of $z^{j-1}$ in $P_j$ (the confluent divided difference of $f$ at $z_1,\dots,z_j$). Write $\omega_j(z)=\prod_{i=1}^j(z-z_i)$, with $\omega_0=1$.

**Theorem.**

1. For each $j$, the number $c_j$ is unchanged by any permutation of $z_1,\dots,z_j$.
2. $P_m(z)=\sum_{j=1}^m c_j\,\omega_{j-1}(z)$; equivalently $P_1=c_1=f(z_1)$ and $P_j=P_{j-1}+c_j\,\omega_{j-1}$ for $2\le j\le m$.

For distinct real nodes and a real function this is the [Newton form of the interpolating polynomial](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/newton-form-of-the-interpolating-polynomial.md), and $c_j$ is the [divided difference](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/divided-differences.md) defined there.

## Depends on

- [Hermite interpolation at complex nodes with repetitions: exactly one polynomial of degree less than m matches a function holomorphic near the nodes](hermite-interpolation-at-repeated-complex-nodes.md), for $P_j$ and the Hermite conditions.
- [Newton form of the interpolating polynomial](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/newton-form-of-the-interpolating-polynomial.md) and [Divided differences](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/divided-differences.md), for the comparison with distinct real nodes.

## Proof depends on

- [Hermite interpolation at complex nodes with repetitions: exactly one polynomial of degree less than m matches a function holomorphic near the nodes](hermite-interpolation-at-repeated-complex-nodes.md), for uniqueness, applied to $f$ and to the zero function.
- [A power factor after repeated differentiation](../../../calculus-in-normed-spaces/analytic-maps/repeated-differentiation-of-an-analytic-power-fa/a-power-factor-after-repeated-differentiation.md): the derivatives of order less than $k$ of a polynomial divisible by $(z-c)^k$ vanish at $c$, so $\omega_{j-1}$ satisfies the zero Hermite conditions at $z_1,\dots,z_{j-1}$.
- [Evaluating the formal derivative](../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md), for the Hermite conditions on polynomials.

## Expansion

- Formalize the theorem.

## Sources

- Derived here.
