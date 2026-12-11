# Radial and unit-sphere parts of the Euclidean Laplacian

In $\mathbb R^3$ use $x=(\rho\sin\phi\cos\theta,\rho\sin\phi\sin\theta,\rho\cos\phi)$ with $\rho>0$, $0<\phi<\pi$ and a local azimuth $\theta$. Write $U(\rho,\phi,\theta)=u(x)$ for real $C^2$ data. Then

$$(\Delta u)(x)=\partial_\rho^2U+\frac2\rho\partial_\rho U+\frac1{\rho^2}\Lambda U,\qquad \Lambda=\partial_\phi^2+\cot\phi\,\partial_\phi+\frac1{\sin^2\phi}\partial_\theta^2.$$

Here $\Lambda$ is the Laplacian of the unit sphere, acting on the angular variables at fixed radius. The polar angle $\phi$ is measured from the positive third coordinate axis.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): here the Cartesian data have order two on an open set.

## Proof depends on

- [Divergence form of the Euclidean Laplacian in a chart](divergence-form-of-the-euclidean-laplacian-in-a-chart.md): the spherical metric is $\operatorname{diag}(1,\rho^2,\rho^2\sin^2\phi)$, so its density is $\rho^2\sin\phi$ on the specified patch. Differentiating this density gives the radial first derivative and the angular cotangent term.
- [Change of variables to spherical coordinates](../../../real-functions/multivariable-calculus/integral-comp-spherical-symm.md): with the azimuth and inclination used here the volume density is $\rho^2\sin\phi$ on the regular patch.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=232), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.2, spherical coordinate map on p. 221, (6.3.5)′–(6.3.7) on p. 222, and Definition 6.3.1, (6.3.8), p. 223.
