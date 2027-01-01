# Radial smoothing away from the complement

Let $K\subset\mathbb C$ be compact and $f:K\to\mathbb C$ continuous, holomorphic on the interior. There is a compactly supported continuous extension $F$ to the plane. Put $\omega(\delta)=\sup_{|u-v|\le\delta}|F(u)-F(v)|$, so $\omega(\delta)\to0$ as $\delta\downarrow0$.

For every $\delta>0$ there is a compactly supported $C^1$ function $g$ on the plane with

$$
\|g-F\|_\infty\le\omega(\delta),\qquad
\|\partial_{\bar z}g\|_\infty\le C\omega(\delta)/\delta
$$

for an absolute constant $C$. Where the distance to $\mathbb C\setminus K$ is greater than $\delta$, one has $g=f$ and $\partial_{\bar z}g=0$.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness is for the usual topology of the complex plane.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): $f$ is continuous on all of $K$ with its subspace topology.
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): take the interior in the plane.
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): complex differentiability is required only on this open interior.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): both norms are suprema over the whole plane.
- [Wirtinger derivative with respect to the conjugate variable](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md)

## Proof depends on

- [Tietze extension into an interval](../../../../Topology/general-topology/tietze-extension.md)
- [Uniform continuity on compact spaces](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Differentiation under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The radial factor in a plane integral](../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)
- [Fubini for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Mean value property on circles](../cauchy-integral-theorem-and-formula/mean-value-property-on-circles.md)
- [Vanishing of the conjugate derivative](../../several-complex-variables/hartogs-extension-theorem/bar-deriv-eq-zero-of-differentiable-at.md)

## Expansion

Normalize the radial bump $(1-|z|^2)_+^2$ to have integral one. In the differentiated convolution subtract the central value of $F$ using the zero integral of the derivative of the bump.

## Sources

Derived here. For the approximation theorem see Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5, Appendix B, Theorem B.31, p. 213 (statement only).
