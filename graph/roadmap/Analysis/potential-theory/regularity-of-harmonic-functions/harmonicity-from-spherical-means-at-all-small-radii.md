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
- [Spherical mean](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md): the linked unit-sphere formula is stated for $n\ge2$. For $n=1$, normalized surface measure on the two endpoints gives each weight $1/2$, as on Kinnunen’s p. 128.
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on


- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for the printed $C^2$ argument, write the mean on the fixed unit sphere. Near any $0<r<\rho_x$, the derivative of $u(x+r\omega)$ is $\nabla u(x+r\omega)\cdot\omega$, uniformly bounded there by compactness. The unit sphere has finite surface measure, so differentiation under its integral is justified.
- [Green's first identity](../green-s-identities-and-green-s-functions/first-green-identity.md): with constant test function one this gives the flux of the gradient through a sphere as the integral of the Laplacian over its ball. For $C^2$ data, the derivative of the spherical mean is this flux divided by the sphere area. It vanishes for $0<r<\rho_x$ under the hypothesis; a Laplacian of either strict sign near $x$ would contradict this.
- [Radius derivative of the spherical mean](spherical-mean-radius-derivative.md)

## Expansion

Justify the convolution approximation for continuous data posed as an exercise in the proof of Kinnunen’s Theorem 4.47, p. 130, under the local hypothesis of Remark 4.48. At each center $x$, the spherical identity holds for every $0<r<\rho_x$; the smoothing argument must not assume a common positive lower bound for the admissible radii on compact subsets.

## Related topics

- [Continuous functions with the mean-value property are smooth and harmonic](mean-value-property-implies-smooth-and-harmonic.md): this statement uses both sphere and volume means on every interior closed ball.
- [Poisson extension of continuous data on a Euclidean ball](../green-s-identities-and-green-s-functions/poisson-extension-on-a-ball.md): harmonic replacement for continuous sphere data.
- [Comparison of subharmonic and harmonic functions](../perron-method-and-harmonic-measure/subharmonic-comparison-with-harmonic-functions.md): the comparison principle uses the local spherical sub-mean condition.
- [Harmonic lifting on a ball](../perron-method-and-harmonic-measure/harmonic-lifting-on-a-ball.md): its hypothesis already allows center-dependent spherical sub-means. Applying the lifting inequality to both $u$ and $-u$ on an interior ball identifies $u$ with the harmonic replacement there. This is a comparison argument, not the convolution argument assigned by Kinnunen.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.9, Theorem 4.47, p. 129](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=132) and [Remark 4.48, p. 130](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=133) (the local-radius formulation). Only the converse for $C^2$ functions is proved there; the convolution argument for continuous functions is assigned as an exercise. The spherical-mean derivative occurs in [Theorem 4.45 and its proof, pp. 128–129](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=131); p. 128 also identifies the one-dimensional endpoint average.
