# Harmonic equation in cylindrical coordinates

Let $u$ be a real $C^2$ function on an open set $\Omega\subset\mathbb R^3$. Write it in terms of distance $r$ from the $z$-axis, azimuth $\theta$ and height $z$ by putting

$$
v(r,\theta,z)=u(r\cos\theta,\,r\sin\theta,\,z).
$$

On a coordinate patch with $r>0$ whose image lies in $\Omega$, the Cartesian equation $u_{xx}+u_{yy}+u_{zz}=0$ is the following equation for $v$:

$$
v_{rr}+\frac{1}{r}v_r+\frac{1}{r^2}v_{\theta\theta}+v_{zz}=0.
$$

## Depends on

- [Euclidean three-space](../../harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Model Sin of pos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/four-point-comparison/constant-curvature-formulas/model-sin-of-pos.md) and [Model Cos of pos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/four-point-comparison/constant-curvature-formulas/model-cos-of-pos.md): at curvature one these functions are the ordinary real sine and cosine.
- [Has Deriv At model Sin](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/derivatives-of-model-trigonometry/has-deriv-at-model-sin.md) and [Has Deriv At model Cos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/derivatives-of-model-trigonometry/has-deriv-at-model-cos.md): at curvature one their derivatives are cosine and negative sine, respectively.
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the scalar identity $\cos^2 t+\sin^2 t=1$ on that page is the identity used when collecting coefficients.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [Definition 4.1, p. 97](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100) (classical harmonic functions on an open set).
- Kinnunen, [§4.14, cylindrical coordinates, pp. 140–142](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=143): the coordinate map and equation on p. 140, and the comparison with the Cartesian Laplacian on p. 142.
