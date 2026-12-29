# Harmonicity from spherical means at all small radii

Let $\Omega\subseteq\mathbb R^n$ be open, $n\ge1$, and let $u:\Omega\to\mathbb R$ be continuous. Suppose that for **each** $x\in\Omega$ there is a number $\rho_x>0$ with $\overline{B(x,\rho_x)}\subseteq\Omega$ such that for **every** $0<r<\rho_x$,

$$
 u(x)=\frac{1}{|\partial B(x,r)|}\int_{\partial B(x,r)}u(y)\,dS(y).
$$

Here $dS$ is surface measure and the denominator is the surface area of that sphere, not the volume of the ball. In dimension one the right side is the average of $u(x-r)$ and $u(x+r)$. Then $u$ is harmonic in $\Omega$: it is twice continuously differentiable there and $\Delta u=0$. The threshold $\rho_x$ may depend on the center; no common positive threshold on compact subsets is assumed.

## Depends on

- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Spherical mean](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Continuous subharmonic function on an open subset of $\mathbb{R}^n$](../perron-method-and-harmonic-measure/continuous-subharmonic-function.md)
- [Harmonic lifting on a ball](../perron-method-and-harmonic-measure/harmonic-lifting-on-a-ball.md)
- [Standard Friedrichs mollifier on Euclidean space](../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Mollification](../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)
- [Regularity of convolution with a compactly supported right factor](regularity-of-convolution-with-a-compactly-supported-right-factor.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Green's first identity](../green-s-identities-and-green-s-functions/first-green-identity.md)
- [Radius derivative of the spherical mean](spherical-mean-radius-derivative.md)

## Expansion

- Equality of a continuous function with its Friedrichs mollification of radius $\varepsilon>0$ at every $x$ with $\overline{B(x,\varepsilon)}\subseteq\Omega$, given the spherical mean identity at $x$ for every $0<r<\varepsilon$ (Kinnunen, proof of Theorem 4.47 and Remark 4.48, p. 130).

## Related topics

- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md)
- [Continuous functions with the mean-value property are smooth and harmonic](mean-value-property-implies-smooth-and-harmonic.md)
- [Surface measure of the unit sphere as a cone measure](../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md)
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Comparison of subharmonic and harmonic functions](../perron-method-and-harmonic-measure/subharmonic-comparison-with-harmonic-functions.md)
- [Green's function and Poisson kernel of a ball](../green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-ball.md)
- [Poisson extension of continuous data on a Euclidean ball](../green-s-identities-and-green-s-functions/poisson-extension-on-a-ball.md)
- [Uniqueness for the Dirichlet problem for Poisson's equation](../maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.9, Theorem 4.47, p. 129](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=132) and [Remark 4.48, p. 130](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=133) (the local-radius formulation). Only the converse for $C^2$ functions is proved there; the convolution argument for continuous functions is assigned as an exercise. The spherical-mean derivative occurs in [Theorem 4.45 and its proof, pp. 128–129](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=131); p. 128 also identifies the one-dimensional endpoint average.
