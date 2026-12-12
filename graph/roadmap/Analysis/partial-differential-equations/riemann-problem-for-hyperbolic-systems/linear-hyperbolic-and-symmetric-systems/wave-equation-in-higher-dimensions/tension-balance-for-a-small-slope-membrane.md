# Tension balance for a small-slope membrane

Let a membrane have constant isotropic tension $T>0$ and constant mass per unit planar area $\rho>0$. Write $z=u(t,x,y)$ for its smooth transverse displacement. In the small-slope approximation, the vertical tension force exerted by the surrounding membrane on a smooth interior patch $D$ of the reference plane is

$$-T\int_{\partial D} \nabla u\cdot\nu\,ds,$$

where $\nu$ points **into** $D$. If tension is the only transverse force, balancing this force with $\int_D\rho\,u_{tt}\,dx\,dy$ on every such patch yields the linear membrane equation

$$\rho\,u_{tt}=T(u_{xx}+u_{yy}).$$

The force formula is linearized in the spatial slope; it is not an exact finite-slope tension law.

## Depends on

- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the spatial gradient records the two components of the membrane slope at fixed time.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the Laplacian on the reference plane is the sum of the two pure spatial second derivatives.

## Proof depends on

- [Directional derivative from the gradient](../../../../real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): the slope in the outward normal direction is $-\nabla u\cdot\nu$. To first order this is the vertical component per unit tension in the pull of the exterior membrane.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): apply planar Stokes to the flux form $T(u_x\,dy-u_y\,dx)$ with the outward-first boundary orientation. Its integral gives $T\int_D\Delta u\,dx\,dy$. Thus the continuous residual $\rho u_{tt}-T\Delta u$ integrates to zero on every disk compactly contained in the membrane; a nonzero value would give a disk of strict sign.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=26), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.1, Example 1.4.2, printed pp. 15–16, including the inward-normal boundary force and (1.4.2); the planar divergence formula with the same normal convention is (A.1.1), p. 401.
