# Taylor–Proudman theorem

In a steady, inviscid, incompressible, barotropic fluid in uniform rotation whose motion is in the leading-order balance between Coriolis, pressure-gradient and conservative body forces, the velocity does not vary along the direction of the rotation axis.

## Statement

Use Cartesian coordinates fixed in a reference frame that rotates with constant angular velocity $\boldsymbol{\Omega}\in\mathbb{R}^3$ relative to an inertial frame, and let $D\subseteq\mathbb{R}^3$ be an open set. Let $\mathbf{u}\in C^1(D;\mathbb{R}^3)$ be the velocity relative to the rotating frame, $p\in C^2(D)$ the pressure, $\rho\colon D\to(0,\infty)$ the density and $\Phi\in C^2(D)$ the geopotential (the sum of the gravitational and centrifugal potentials). Assume:

1. the fluid is incompressible: $\nabla\cdot\mathbf{u}=0$ in $D$;
2. the fluid is barotropic: there are an open interval $I\supseteq p(D)$ and a function $F\in C^1(I;(0,\infty))$ such that $\rho=F\circ p$ in $D$ (constant density is the case of constant $F$);
3. the flow satisfies the steady, inviscid momentum balance of the rotating frame with the advective acceleration $(\mathbf{u}\cdot\nabla)\mathbf{u}$ neglected, which is the leading-order balance of the steady Euler equations as the Rossby number tends to zero:

$$
2\boldsymbol{\Omega}\times\mathbf{u}=-\frac{1}{\rho}\nabla p-\nabla\Phi\quad\text{in }D.
$$

Then

$$
(\boldsymbol{\Omega}\cdot\nabla)\mathbf{u}=\mathbf{0}\quad\text{in }D.
$$

In particular, if $\boldsymbol{\Omega}=\Omega\,\mathbf{e}_z$ with $\Omega\neq0$, then $\partial\mathbf{u}/\partial z=\mathbf{0}$ in $D$, so every component of $\mathbf{u}$ is constant along each segment parallel to the rotation axis that is contained in $D$.

The proof takes the curl of the balance: with $h(s)=\int_{s_0}^{s}F(\sigma)^{-1}\,d\sigma$ for a fixed $s_0\in I$, the right-hand side equals $-\nabla(h\circ p+\Phi)$, whose curl vanishes, while $\nabla\times(2\boldsymbol{\Omega}\times\mathbf{u})=2\boldsymbol{\Omega}\,(\nabla\cdot\mathbf{u})-2(\boldsymbol{\Omega}\cdot\nabla)\mathbf{u}$ for constant $\boldsymbol{\Omega}$.

## Depends on

- [Geostrophic balance](../geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

None.

## Sources

- S. S. Hough, *On the application of harmonic analysis to the dynamical theory of the tides. Part I. On Laplace's ‘oscillations of the first species’, and on the dynamics of ocean currents*, Philosophical Transactions of the Royal Society of London, Series A 189 (1897).
- J. Proudman, *On the motion of solids in a liquid possessing vorticity*, Proceedings of the Royal Society of London, Series A 92 (1916).
- G. I. Taylor, *Motion of solids in fluids when the flow is not irrotational*, Proceedings of the Royal Society of London, Series A 93 (1917).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics: Fundamentals and Large-Scale Circulation*, 2nd ed., Cambridge University Press (2017).
