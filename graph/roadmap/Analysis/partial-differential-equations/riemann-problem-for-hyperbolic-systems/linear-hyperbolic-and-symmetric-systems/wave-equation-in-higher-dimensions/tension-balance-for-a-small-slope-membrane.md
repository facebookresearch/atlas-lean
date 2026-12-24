# Tension balance for a small-slope membrane

Let $T>0$ and $\rho>0$ be constants, let $\Omega\subseteq\mathbb R^2$ be open and $I$ an open time interval, and let $u:I\times\Omega\to\mathbb R$ be $C^2$. In the small-slope model of a membrane $z=u(t,x,y)$ with tension $T$ and surface density $\rho$, the vertical force exerted on a patch $D$ by the surrounding membrane is taken to be $-T\int_{\partial D}\nabla u\cdot\nu\,ds$, where $\nu$ is the unit normal pointing **into** $D$. Suppose that, at every time $t\in I$ and for every smooth bounded domain $D$ with $\overline D\subset\Omega$,

$$\int_D\rho\,u_{tt}\,dx\,dy=-T\int_{\partial D}\nabla u\cdot\nu\,ds.$$

Then $\rho\,u_{tt}=T(u_{xx}+u_{yy})$ on $I\times\Omega$. Conversely, every $C^2$ solution of this equation satisfies the balance on every such patch.

The force law is a linearization in the slope and enters only as a hypothesis; it is not an exact finite-slope tension law.

## Depends on

- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the spatial gradient records the two components of the membrane slope at fixed time.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the Laplacian on the reference plane is the sum of the two pure spatial second derivatives.

## Proof depends on

- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): apply planar Stokes to the flux form $T(u_x\,dy-u_y\,dx)$ with the outward-first boundary orientation. Its integral gives $T\int_D\Delta u\,dx\,dy$. Thus the continuous residual $\rho u_{tt}-T\Delta u$ integrates to zero on every disk compactly contained in the membrane; a nonzero value would give a disk of strict sign.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=26), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.1, Example 1.4.2, printed pp. 15–16, including the inward-normal boundary force and (1.4.2); the planar divergence formula with the same normal convention is (A.1.1), p. 401.
