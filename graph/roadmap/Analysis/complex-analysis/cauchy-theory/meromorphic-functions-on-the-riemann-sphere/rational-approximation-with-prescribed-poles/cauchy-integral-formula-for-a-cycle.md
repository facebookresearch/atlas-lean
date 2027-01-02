# Cauchy integral formula for a cycle

Let $\Gamma$ be a [cycle](../../isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md) in an open set $U\subseteq\mathbb C$ that is homologous to zero in $U$, and let $f$ be [holomorphic](../../cauchy-riemann-equations/holomorphic-function.md) on $U$. Then every point $z$ of $U$ off the trace of $\Gamma$ satisfies

$$n(\Gamma;z)f(z)=\frac1{2\pi i}\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta,$$

where $n(\Gamma;z)$ is the winding number of $\Gamma$ about $z$, and the integral over $\Gamma$ is the integer combination of its path integrals.

## Depends on

- [Winding number and null homology for a planar cycle](../../isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Joint continuity of the divided difference](../../divided-differences/continuous-on-uncurry-dslope.md)
- [The divided differences of a holomorphic function are holomorphic](../../isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md)
- [Holomorphic dependence after integration over a planar chain](../../cauchy-integral-theorem-and-formula/holomorphic-parameter-integrals/chain-integral-holomorphic-in-the-parameter.md)
- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md)
- [First derivative of a Cauchy-type integral](../../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md)
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md)
- [Lagrange interpolation over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): a polynomial with prescribed values at the endpoints of the paths of $\Gamma$, which need not be closed.
- [A function with zero derivative on a region is constant](../../cauchy-riemann-equations/zero-derivative-on-region-is-constant.md)
- [Cauchy-type integrals vanish at infinity](../../winding-numbers-of-closed-piecewise-c1-paths/tendsto-curve-integral-div-sub-cocompact.md)
- [An entire function of sublinear growth is constant](../../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=97), version 1.10 (November 5, 2026), §4.2, Theorem 4.2.2, pp. 97–98.
- Version read: J. Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026), PDF SHA-256 e36ed0826abe88402553dcd96230899a6b6477988e29754878d10efbe818a1b1.
