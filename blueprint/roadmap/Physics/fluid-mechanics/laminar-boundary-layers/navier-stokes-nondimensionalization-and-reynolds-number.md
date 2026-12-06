# Nondimensionalization of the incompressible Navier–Stokes equations and Reynolds-number scaling

Rescaling the incompressible Navier–Stokes equations by characteristic length $L$, speed $U$, density $\rho$, and kinematic viscosity $\nu > 0$ isolates the single dimensionless Reynolds number $\mathrm{Re} = UL/\nu$, separating inertial and viscous pressure scalings.

**Theorem.** Let $L, U, \rho, \nu > 0$ with dynamic viscosity $\mu = \rho\nu > 0$, let $\Omega \subseteq \mathbb{R}^3$ be open, and let $(\mathbf{u}, p)$ be a $C^2$ solution of the constant-density incompressible Navier–Stokes equations with conservative body force $-\rho\nabla\Phi$:

$$
\rho\left(\frac{\partial\mathbf{u}}{\partial t} + (\mathbf{u}\cdot\nabla)\mathbf{u}\right) = -\nabla(p + \rho\Phi) + \mu\Delta\mathbf{u}, \qquad \nabla\cdot\mathbf{u} = 0.
$$

Define the **Reynolds number** $\mathrm{Re} = \frac{UL}{\nu} = \frac{\rho UL}{\mu} > 0$ and dimensionless variables $\mathbf{x}^* = \mathbf{x}/L$, $t^* = U t / L$, $\mathbf{u}^* = \mathbf{u}/U$, and inertial modified pressure $p^* = (p + \rho\Phi)/(\rho U^2)$.

**1. Inertial dimensionless form.** In starred coordinates, $(\mathbf{u}^*, p^*)$ satisfies

$$
\frac{\partial\mathbf{u}^*}{\partial t^*} + (\mathbf{u}^*\cdot\nabla^*)\mathbf{u}^* = -\nabla^* p^* + \frac{1}{\mathrm{Re}}\,\Delta^*\mathbf{u}^*, \qquad \nabla^*\cdot\mathbf{u}^* = 0.
$$

Thus the dimensionless fields of two geometrically similar flows with identical dimensionless boundary and initial conditions and equal Reynolds numbers solve the same dimensionless initial-boundary-value problem.

**2. Viscous (Stokes) pressure rescaling.** Defining instead the viscous pressure scale $p_v^* = (p + \rho\Phi)/(\mu U / L) = \mathrm{Re}\,p^*$ yields

$$
\mathrm{Re}\left(\frac{\partial\mathbf{u}^*}{\partial t^*} + (\mathbf{u}^*\cdot\nabla^*)\mathbf{u}^*\right) = -\nabla^* p_v^* + \Delta^*\mathbf{u}^*, \qquad \nabla^*\cdot\mathbf{u}^* = 0,
$$

which formally reduces to the linear steady Stokes equations $\nabla^* p_v^* = \Delta^*\mathbf{u}^*$ as $\mathrm{Re} \to 0^+$ at fixed $O(1)$ geometry and velocity.

## Context

Core undergraduate-to-graduate scaling principle of viscous fluid mechanics, explaining why $\mathrm{Re} \gg 1$ makes the viscous term a singular perturbation confined to thin boundary layers while $\mathrm{Re} \ll 1$ yields Stokes flow.

The physical similarity principle (Reynolds dynamic similarity) reads this as saying that such flows share the same dimensionless velocity and pressure fields; that needs a class in which the problem has at most one solution, and even on a bounded domain the pressure is fixed only up to an added function of time.

## Depends on

- [Number of independent dimensionless groups](../../quantities-and-measurement/quantity-calculus-and-dimensionless-groups/finrank-ker-mul-vec-lin.md)

## Proof depends on

None.

## Expansion

Apply the chain rule $\nabla = L^{-1}\nabla^*$, $\partial_t = (U/L)\partial_{t^*}$, and $\Delta = L^{-2}\Delta^*$ to the dimensional momentum and continuity equations, dividing by $\rho U^2 / L$ for part 1 and by $\mu U / L^2$ for part 2.

## Sources

- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Section 4.7, pp. 211–216, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- D. Tong, *Fluid Mechanics* (University of Cambridge lecture notes), Chapter 3, Section 3.3.1, eq. (3.17), [lecture notes PDF](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
