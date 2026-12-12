# Womersley's exact oscillatory arterial blood flow theorem

This node covers J. R. Womersley's exact fluid-mechanical solution (1955) for pulsatile, axisymmetric laminar arterial blood flow driven by a time-harmonic axial pressure gradient. Consider an incompressible Newtonian fluid of density $\rho > 0$ and kinematic viscosity $\nu = \mu / \rho > 0$ in a long rigid circular artery of radius $R > 0$ driven by pressure gradient $-\partial_z p = A e^{i\omega t}$ (frequency $\omega > 0$). Under parallel axisymmetric flow $u(r, t) = \hat{u}(r) e^{i\omega t}$ with no-slip boundary condition $u(R, t) = 0$ and regularity at $r = 0$, the Navier–Stokes momentum equation reduces linearly to the modified Bessel equation

$$
\frac{d^2 \hat{u}}{dr^2} + \frac{1}{r}\,\frac{d\hat{u}}{dr} - \frac{i\omega}{\nu}\,\hat{u} = -\frac{A}{\mu}.
$$

Defining the dimensionless *Womersley number* $\alpha = R\sqrt{\omega / \nu}$, Womersley derived the exact closed-form velocity profile and volumetric flow rate:

$$
\hat{u}(r) = \frac{A}{i\omega\rho}\left(1 - \frac{J_0\bigl(i^{3/2}\alpha\, r / R\bigr)}{J_0\bigl(i^{3/2}\alpha\bigr)}\right), \qquad \hat{Q} = \frac{\pi R^2 A}{i\omega\rho}\left(1 - \frac{2 J_1\bigl(i^{3/2}\alpha\bigr)}{i^{3/2}\alpha\, J_0\bigl(i^{3/2}\alpha\bigr)}\right),
$$

proving exact convergence to quasi-steady parabolic Poiseuille flow in phase with pressure as $\alpha \to 0^+$ and to an inviscid plug-like core lagging pressure by $\pi/2$ with thin Stokes boundary layer $O(R/\alpha)$ as $\alpha \to \infty$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reduction of axisymmetric parallel pulsatile Navier–Stokes flow in a circular tube to the inhomogeneous Bessel ODE parameterized by the Womersley number $\alpha = R\sqrt{\omega/\nu}$.
2. Exact derivation of Womersley's velocity profile $\hat{u}(r)$ and cross-sectional volumetric flow $\hat{Q}$ in terms of Bessel functions $J_0, J_1$.
3. Rigorous asymptotic limits as $\alpha \to 0^+$ (recovering Poiseuille's parabolic profile and $Q = \frac{\pi R^4}{8\mu} A$) and $\alpha \to \infty$ (inviscid plug core with $\pi/2$ phase lag and Stokes boundary layer).

## Sources

- J. R. Womersley, "Method for the calculation of velocity, rate of flow and viscous drag in arteries when the pressure gradient is known", *Journal of Physiology* 127 (1955), 553–563.
- J. P. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer, New York, 2009, Chapter 11.
