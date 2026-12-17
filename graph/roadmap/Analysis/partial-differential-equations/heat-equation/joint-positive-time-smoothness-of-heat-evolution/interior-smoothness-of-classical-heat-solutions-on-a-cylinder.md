# Interior smoothness of a classical heat solution on a cylinder

Let $U\subset\mathbb R^n$ be open, let $T>0$ and write $U_T=U\times(0,T]$. Suppose the real function $u$ is classical on this cylinder: it has continuous spatial derivatives through order two and a continuous first time derivative, and satisfies

$$
\partial_t u=\Delta_xu,\qquad \Delta_xu=\sum_{j=1}^n\partial_{x_j}^2u.
$$

Then $u$ is jointly $C^\infty$ in the interior $U\times(0,T)$. This is an interior conclusion; no smoothness of the initial data is asserted.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Parabolic boundary of a space-time cylinder](../parabolic-boundary.md): here the spatial coordinate is written first.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on


- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): localization keeps the derivatives of the cutoff away from the point where the kernel is singular, allowing differentiation of the resulting integral.
- [The forcing term produced by a space-time cutoff](heat-cutoff-forcing.md)
- [Localized heat-kernel representation before integration by parts](cutoff-heat-potential-smooth.md)

## Expansion

Justify the localized heat-kernel representation when the solution has only continuous spatial derivatives through order two and a continuous first time derivative. Establish the spatial integration by parts that removes the derivative of the solution, using the cutoff support to eliminate spatial boundary terms and keep the differentiated integrand away from the kernel singularity. With the kernel gradient taken in the integration variable $y$, the product rule in this step gives $\partial_s\eta+\Delta_y\eta$ as the coefficient multiplying the undifferentiated kernel, rather than $\partial_s\eta-\Delta_y\eta$ as printed on p. 23.

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), [*Parabolic Partial Differential Equations*, version of 23 June 2017, §1.6, Theorem 1.6.1](https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=22), pp. 22–23; the cylinder and differentiability conventions are in §1.1, pp. 6–7. The equation has diffusivity one.
- Gautam Iyer, [*Brief notes on Introduction to Differential Equations*, “The heat equation,” Proposition 24](https://www.math.cmu.edu/~gautam/c/2026-632/notes/heat.html#p-interior-regularity), Carnegie Mellon 21-632, 2026 (course page © 2026, read 11 December 2026); independent interior regularity statement and cutoff proof sketch.

## Related topics

- [The heat convolution is smooth at positive time](../heat-convolution-smooth.md): smoothness for a whole-space convolution of bounded data rather than an arbitrary solution on the cylinder.
