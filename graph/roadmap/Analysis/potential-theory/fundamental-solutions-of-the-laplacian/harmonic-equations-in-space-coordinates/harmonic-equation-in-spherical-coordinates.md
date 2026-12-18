# Harmonic equation in spherical coordinates

Let $u:\Omega\to\mathbb R$ be $C^2$ on an open set $\Omega\subset\mathbb R^3$. Use $r$ for the distance from the origin, $\theta$ for azimuth in the $xy$-plane and $\phi$ for inclination from the positive $z$-axis. The coordinate expression of $u$ is

$$
v(r,\theta,\phi)=u(r\sin\phi\cos\theta,\,r\sin\phi\sin\theta,\,r\cos\phi).
$$

On a coordinate patch with image in $\Omega$, $r>0$ and $0<\phi<\pi$, the Cartesian equation $u_{xx}+u_{yy}+u_{zz}=0$ takes the form

$$
v_{rr}+\frac{2}{r}v_r+\frac{1}{r^2}\left(
  \frac{v_{\theta\theta}}{\sin^2\phi}
 +\frac{1}{\sin\phi}\,\partial_\phi(\sin\phi\,v_\phi)
\right)=0.
$$

## Depends on

- [Euclidean three-space](../../harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Model Sin of pos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/four-point-comparison/constant-curvature-formulas/model-sin-of-pos.md) and [Model Cos of pos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/four-point-comparison/constant-curvature-formulas/model-cos-of-pos.md): at curvature one these functions are the ordinary real sine and cosine.
- [Has Deriv At model Sin](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/derivatives-of-model-trigonometry/has-deriv-at-model-sin.md) and [Has Deriv At model Cos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/derivatives-of-model-trigonometry/has-deriv-at-model-cos.md): at curvature one their derivatives are cosine and negative sine, respectively.
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the scalar identity $\cos^2 t+\sin^2 t=1$ on that page is the identity used when collecting coefficients.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [Definition 4.1, p. 97](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100) (classical harmonic functions on an open set).
- Kinnunen, [§4.14, spherical coordinates, pp. 142–146](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=145): the coordinate map and expanded equation on p. 142, the angular derivative form at the top of p. 143, and the comparison with Cartesian derivatives on p. 146.

## Related topics

- [Change of variables to spherical coordinates](../../../real-functions/multivariable-calculus/integral-comp-spherical-symm.md)
