# Isobaric pressure-coordinate primitive equations

Under hydrostatic balance pressure decreases strictly with height, so it can replace height as the vertical coordinate; in that coordinate the horizontal pressure-gradient force becomes minus the isobaric gradient of geopotential, and mass continuity becomes a linear divergence condition on $(u, v, \omega)$.

Work on a local tangent plane with $x$ eastward, $y$ northward, $z$ upward (on the sphere the horizontal metric terms transform unchanged). Let $\rho > 0$, $p > 0$, $T > 0$ and the velocity $(u, v, w)$ be $C^1$, let $g > 0$ be constant, assume hydrostatic balance $\partial p/\partial z = -\rho g < 0$, and assume the dry ideal gas law $p = \rho R_dT$. Then $z \mapsto p(x, y, z, t)$ is strictly decreasing, so it has a $C^1$ inverse $z(x, y, p, t)$; set the geopotential $\Phi = gz$ and $\omega = Dp/Dt$. Then:

$$
-\frac{1}{\rho}\nabla_z p = -\nabla_p\Phi, \qquad \frac{\partial\Phi}{\partial p} = -\frac{1}{\rho} = -\frac{R_dT}{p},
$$

where $\nabla_z$ and $\nabla_p$ are horizontal gradients at fixed $z$ and fixed $p$; the first equality in the second display uses hydrostatic balance and the second uses the gas law. The mass-continuity equation $D\rho/Dt + \rho\nabla\cdot\mathbf{u} = 0$ is equivalent to

$$
\left(\frac{\partial u}{\partial x}\right)_p + \left(\frac{\partial v}{\partial y}\right)_p + \frac{\partial\omega}{\partial p} = 0,
$$

and with $D/Dt = \partial_t + u\partial_x + v\partial_y + \omega\partial_p$ the horizontal momentum and thermodynamic equations become

$$
\frac{D\mathbf{v}}{Dt} + f\mathbf{k}\times\mathbf{v} = -\nabla_p\Phi + \mathbf{F}, \qquad c_p\frac{DT}{Dt} - \frac{R_dT}{p}\,\omega = \dot q,
$$

with $\mathbf{v} = (u, v)$, Coriolis parameter $f$, friction $\mathbf{F}$ and heating $\dot q$ per unit mass. Density no longer appears in the momentum or continuity equations.

## Depends on

- [Thin-atmosphere primitive equations and traditional Coriolis approximation](thin-atmosphere-primitive-equations-and-traditional-approximation.md)
- [Hydrostatic pressure profile in height coordinates](../../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure.md)

## Proof depends on

- [Thin-atmosphere primitive equations and traditional Coriolis approximation](thin-atmosphere-primitive-equations-and-traditional-approximation.md)

## Expansion

Differentiating $p(x, y, z(x, y, p, t), t) = p$ in $x$ at fixed $p$ gives $(\partial p/\partial x)_z = -(\partial p/\partial z)(\partial z/\partial x)_p = \rho g(\partial z/\partial x)_p$, which is the first identity; the $y$ component is identical. For continuity, the change of variables $(x, y, z) \mapsto (x, y, p)$ has Jacobian $\lvert\partial z/\partial p\rvert = 1/(\rho g)$, so the mass measure $\rho\,dx\,dy\,dz$ equals $dx\,dy\,dp/g$; conservation of mass in every material volume with constant $g$ is then the isobaric divergence condition.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 3.1, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 2.6, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
