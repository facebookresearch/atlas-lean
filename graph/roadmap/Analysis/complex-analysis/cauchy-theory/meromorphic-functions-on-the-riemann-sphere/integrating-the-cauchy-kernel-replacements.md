# Integrating the Cauchy kernel replacements

Let $K\subset\mathbb C$ be compact with connected complement, $\delta>0$ and $g$ a compactly supported $C^1$ function on the plane. Suppose $\partial_{\bar z}g$ vanishes wherever the distance to the complement of $K$ exceeds $\delta$. Then there is a function $G$ holomorphic on a neighbourhood of $K$ with

$$
|g(z)-G(z)|\le C\delta\|\partial_{\bar z}g\|_\infty\qquad(z\in K)
$$

for an absolute constant $C$.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness is for the usual topology of the complex plane.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): it is the complement of $K$, not $K$ itself, that must be connected.
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): $G$ is complex differentiable on an open neighbourhood of $K$.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): $\|\partial_{\bar z}g\|_\infty$ is the supremum of $|\partial_{\bar z}g|$ over the plane.
- [Wirtinger derivative with respect to the conjugate variable](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [A square-root replacement for the Cauchy kernel](a-square-root-replacement-for-the-cauchy-kernel.md)
- [The Cauchy–Pompeiu formula](../cauchy-green-transform-and-the-d-bar-equation/cauchy-green-transform-bar-deriv.md)
- [Local integrability of the Cauchy–Green kernel](../cauchy-green-transform-and-the-d-bar-equation/locally-integrable-cauchy-green-kernel.md)
- [The radial factor in a plane integral](../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)

## Expansion

Use a single replacement on each half-open mesh square of side $\delta$ meeting the nonzero set of the conjugate derivative. Integrate the two coefficients separately and split the error into a disc and its exterior.

## Sources

Derived here. For the approximation theorem see Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5, Appendix B, Theorem B.31, p. 213 (statement only).
