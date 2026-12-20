# Convex bodies from rotated short-time heat loss

Let $K$ be a compact convex body in the plane with smooth boundary and strictly positive curvature. Start free whole-plane heat flow from $\mathbf1_K$. In each experiment the diffusion tensor is constant and known: its eigenvalues are $b^2<a^2$, with $b>0$, and the direction of its $b^2$ axis is the labeled angle $\phi$. Let $H_\phi(t)$ be the integral of the resulting temperature over $K$. The data are just its common initial limit $A=|K|$ and the function

$$L(\phi)=\lim_{t\downarrow0}\frac{A-H_\phi(t)}{\sqrt t}.$$

Heat is not absorbed at the boundary. No higher short-time coefficient or finite-time value is supplied. Write $h(\theta)$ for the support function at the unit normal $n_\theta=(\cos\theta,\sin\theta)$ and $\rho=h+h''$ for the radius of curvature in this normal-angle coordinate.

The rotated losses depend only on $\rho_e(\theta)=(\rho(\theta)+\rho(\theta+\pi))/2$ and determine it, and hence they determine the central symmetral $(K+(-K))/2$ in the labeled coordinates.

## Depends on

- [Support function](../../../../../Geometry/convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/supp-func.md): $h(\theta)=\max_{x\in K}x\cdot n_\theta$, and through it the radius of curvature $\rho$.
- [Fundamental solution of the heat equation](../../../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md): the heat flow from $\mathbf1_K$, under a constant tensor after a linear change of coordinates.

## Proof depends on

- [Fourier coefficients determine a continuous function](eq-of-fourier-coeff-eq.md): recovering $\rho_e$ and the support function of the symmetral from their Fourier coefficients.

## Expansion

- The heat flow under a constant tensor $D$ as convolution with the centered Gaussian of covariance $2tD$, and the resulting formula $H_\phi(t)=\mathbb E|K\cap(K+\sqrt t\,Z_\phi)|$.
- The boundary of a smooth convex body of positive curvature, parametrized by its normal angle through the support function, with radius of curvature $h+h''$.
- Cauchy's projection formula in the plane: the length of the projection of $K$ onto a line, as an integral of $\rho$ against $|\cos|$.
- The Fourier coefficients of $\sqrt{b^2\cos^2t+a^2\sin^2t}$: zero at odd frequencies and nonzero at even ones when $b<a$.
- Minkowski sums and the central symmetral; a convex body is determined by its support function.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.18), (3.2.20), (3.2.22) and (3.2.24), printed p. 111, for the planar heat equation and isotropic Gaussian convolution.

The main result is derived here.
