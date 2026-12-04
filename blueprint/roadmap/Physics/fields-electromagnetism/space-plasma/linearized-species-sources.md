# First-order charge and current about a resting plasma

An electron density perturbation changes charge at first order. At a resting equilibrium it does not multiply the first-order velocity in the linear current: that product is second order.

Let electrons have charge $-e$ with $e>0$. Take a fixed, uniform background with charge density $+en_0$, $n_0>0$, and zero current. At equilibrium the electron density is $n_0$ and the bulk velocity is zero. For smooth perturbations write $n=n_0+\eta n_1$ and $u=\eta u_1$, where $\eta$ is a dimensionless amplitude. Using the species charge and particle flux, the coefficients of $\eta$ in net charge density $\rho$ and current density $J$ are

$$
\rho_1=-e n_1,\qquad J_1=-e n_0 u_1.
$$

If electrons satisfy the source-free number balance $\partial_t n+\nabla\cdot(nu)=0$ to first order, its linearization is $\partial_t n_1+n_0\nabla\cdot u_1=0$. Hence $\partial_t\rho_1+\nabla\cdot J_1=0$. Neutrality of the equilibrium does not impose $n_1=0$ on every perturbation.

## Depends on

- [Velocity moments of a plasma species](species-velocity-moments.md)

## Proof depends on

- [Velocity moments of a plasma species](species-velocity-moments.md)

## Expansion

Substitute into $\rho=en_0-en$ and $J=-enu$. The equilibrium charges cancel, and $nu=\eta n_0u_1+\eta^2 n_1u_1$. The same product occurs inside the divergence in the number balance. Retaining the coefficient of $\eta$ and multiplying the balance by $-e$ gives charge continuity. The zero equilibrium velocity matters: with a background flow $u_0$, the first-order flux also contains $n_1u_0$.

## Sources

- Richard Fitzpatrick, *Plasma Physics*, [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.5)–(4.8) for the species contributions to charge and current; [Moments of Kinetic Equation](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node47.html), Eq. (4.36) for species continuity.
- Fitzpatrick, [Plane Waves in Homogeneous Plasmas](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node63.html), opening paragraph and Eq. (5.1) for the expansion about homogeneous rest. The fixed-ion specialization above follows by substituting those charge and flux definitions in the balance.
