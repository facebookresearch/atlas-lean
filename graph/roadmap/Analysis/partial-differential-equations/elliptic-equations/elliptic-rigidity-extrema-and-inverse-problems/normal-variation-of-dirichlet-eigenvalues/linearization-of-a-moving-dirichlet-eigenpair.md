# Linearization of a moving Dirichlet eigenpair

Let $(\lambda,u)$ be a real Dirichlet eigenpair of $-\Delta$ on a bounded smooth domain $\Omega$: $u\not\equiv0$, $(\Delta+\lambda)u=0$ in $\Omega$, and $u=0$ on $\Sigma=\partial\Omega$. Suppose $\lambda$ is simple, meaning that its eigenspace is one-dimensional. Under a smooth normal boundary displacement of speed $h$ along the inward normal $\nu$, write $\dot\lambda$ for the eigenvalue derivative and $w$ for the variation of a smooth eigenfunction branch at a **fixed spatial point**, with its trace taken from the interior. The branch satisfies $u_0=u$ and $-\Delta u_\varepsilon=\lambda_n(\Omega_\varepsilon)u_\varepsilon$ on $\Omega_\varepsilon$ with zero boundary values, where $\lambda=\lambda_n(\Omega)$, and the fields extend smoothly in $(\varepsilon,x)$ across the moving boundary. Then the first-order equations are

$$(\Delta+\lambda)w=-\dot\lambda\,u\quad\text{in }\Omega,\qquad w=-h\,\partial_\nu u\quad\text{on }\Sigma.$$

The derivative of the zero value followed along the moving boundary is zero; $w$ itself need not vanish there. Here $\partial_\nu u=\nabla u\cdot\nu$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Inward normal boundary displacement](inward-normal-boundary-displacement.md)
- [Dirichlet spectrum of an open set](../../../p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): use the negative of the outward normal derivative.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [The chain rule for gradients](../../../../real-functions/multivariable-calculus/gradient/gradient-comp.md): apply the chain rule to $u_\varepsilon(x_\varepsilon)=0$; the derivative of the spatial argument adds $h\partial_\nu u$.
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): for the smooth eigenfunction branch interchange the parameter derivative with the spatial derivatives at fixed interior points.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=373), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, (13.1.4)–(13.1.5), p. 359; §13.1.4, proof of Theorem 13.1.8, (13.1.10)–(13.1.11), p. 363.
