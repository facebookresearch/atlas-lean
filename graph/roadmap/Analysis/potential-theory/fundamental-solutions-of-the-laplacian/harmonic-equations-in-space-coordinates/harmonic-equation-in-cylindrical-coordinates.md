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
- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Expansion

Attach the derivatives of sine and cosine and their sum-of-squares identity used in the coordinate calculation (Kinnunen, §4.14, pp. 140–142).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [Definition 4.1, p. 97](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100) (classical harmonic functions on an open set).
- Kinnunen, [§4.14, cylindrical coordinates, pp. 140–142](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=143): the coordinate map and equation on p. 140, and the comparison with the Cartesian Laplacian on p. 142.
