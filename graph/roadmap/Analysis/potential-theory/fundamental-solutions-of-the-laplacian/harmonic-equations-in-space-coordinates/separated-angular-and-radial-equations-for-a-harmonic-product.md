# Separated angular and radial equations for a harmonic product

Consider a spherical coordinate patch in $\mathbb R^3$ with radius $r$ in an open interval $I\subset(0,\infty)$ and angles $(\theta,\phi)$ in an open angular patch $V$. Here $\theta$ is the azimuth and $0<\phi<\pi$ is the inclination from the positive $z$-axis. Suppose a real harmonic function on this patch has coordinate expression

$$
v(r,\theta,\phi)=A(\theta,\phi)B(r),\qquad (r,\theta,\phi)\in I\times V,
$$

with $C^2$ factors and product not identically zero. There is a single real constant $\mu$ for which the angular and radial factors satisfy, respectively,

$$
\begin{aligned}
\frac{1}{\sin^2\phi}\,\partial_{\theta}^2 A
 +\frac{1}{\sin\phi}\,\partial_\phi\!\left(\sin\phi\,\partial_\phi A\right)
 +\mu A &= 0 &&\text{on }V,\\
r^2B''(r)+2rB'(r)-\mu B(r) &= 0 &&\text{on }I.
\end{aligned}
$$

## Depends on

- [Euclidean three-space](../../harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Radial and unit-sphere parts of the Euclidean Laplacian](../euclidean-laplacian-in-curvilinear-coordinates/radial-and-unit-sphere-parts-of-the-euclidean-laplacian.md)
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Model Sin of pos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/four-point-comparison/constant-curvature-formulas/model-sin-of-pos.md), [Model Cos of pos](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/four-point-comparison/constant-curvature-formulas/model-cos-of-pos.md) and [Has Deriv At model Sin](../../../../Geometry/metric-geometry/alexandrov-curvature-bounds/derivatives-of-model-trigonometry/has-deriv-at-model-sin.md): at curvature one these say that the real cosine is the derivative of the real sine.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [Definition 4.1, p. 97](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100) (classical harmonic functions on an open set).
- Kinnunen, [§4.14, Remark 4.64, p. 146](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=149): product ansatz, common separation constant and the two factor equations. The quotient comparison is made where both factors are nonzero; the two undivided equations are stated at the end of the remark.

## Related topics

- [Change of variables to spherical coordinates](../../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md)
