# Hoskins Q-vector form of the quasi-geostrophic omega equation

On an $f$-plane with constant static stability, the forcing of the quasi-geostrophic omega equation is exactly $-2\nabla\cdot\mathbf{Q}$, where $\mathbf{Q}$ measures how the geostrophic wind stretches and rotates the temperature gradient; Q-vector convergence is a forcing for ascent.

Let $f = f_0 \ne 0$ be constant ($\beta = 0$), $\sigma > 0$ constant, $-\partial\Phi/\partial p = R_dT/p$, $\Phi \in C^4$ and $\mathbf{v}_g = (u_g, v_g) = f_0^{-1}\mathbf{k}\times\nabla\Phi$. Define

$$
\mathbf{Q} = (Q_1, Q_2) = \left(-\frac{R_d}{p}\frac{\partial\mathbf{v}_g}{\partial x}\cdot\nabla T, \; -\frac{R_d}{p}\frac{\partial\mathbf{v}_g}{\partial y}\cdot\nabla T\right).
$$

Then the forcing of the [traditional omega equation](quasi-geostrophic-omega-equation.md) equals $-2\nabla\cdot\mathbf{Q}$, so

$$
\sigma\nabla^2\omega + f_0^2\frac{\partial^2\omega}{\partial p^2} = -2\nabla\cdot\mathbf{Q}.
$$

For single-mode fields as on the omega-equation page, ascent ($\omega < 0$) occurs exactly where $\nabla\cdot\mathbf{Q} < 0$. On a beta-plane the right side gains the additional scalar term $f_0\beta\,\partial v_g/\partial p$, with $v_g$ the meridional geostrophic component; that case is not covered here.

**Gradient tendency.** With $D_g = \partial_t + \mathbf{v}_g\cdot\nabla$ at fixed $p$, the exact identity is

$$
D_g(\nabla T) = \nabla(D_gT) + \frac{p}{R_d}\mathbf{Q}.
$$

Hence, where $\nabla(D_gT) = 0$ (for example, temperature conserved under geostrophic advection in this horizontal approximation), $D_g\lvert\nabla T\rvert^2 = 2(p/R_d)\,\mathbf{Q}\cdot\nabla T$, and $\mathbf{Q}\cdot\nabla T > 0$ marks geostrophic frontogenesis.

## Depends on

- [Traditional quasi-geostrophic omega equation](quasi-geostrophic-omega-equation.md)
- [Isobaric thermal wind and the veering–backing temperature advection rule](../rotating-equations-and-balanced-winds/thermal-wind-in-isobaric-coordinates-and-temperature-advection.md)

## Proof depends on

- [Traditional quasi-geostrophic omega equation](quasi-geostrophic-omega-equation.md)
- [Isobaric thermal wind and the veering–backing temperature advection rule](../rotating-equations-and-balanced-winds/thermal-wind-in-isobaric-coordinates-and-temperature-advection.md)

## Expansion

Expand both forcing terms of the traditional equation using the thermal wind $\partial\mathbf{v}_g/\partial p = -(R_d/(f_0p))\mathbf{k}\times\nabla T$. The terms containing $\mathbf{v}_g\cdot\nabla$ applied to second derivatives of $T$ cancel between the vorticity and thermal parts, and the remaining products of first derivatives assemble into $-2(\partial_xQ_1 + \partial_yQ_2)$, using $\partial_xu_g + \partial_yv_g = 0$. For the gradient tendency, $D_g(\partial_xT) = \partial_x(D_gT) - \partial_xu_g\,\partial_xT - \partial_xv_g\,\partial_yT$, and similarly in $y$.

## Sources

- B. J. Hoskins, I. Draghici, and H. C. Davies, A new look at the omega-equation, Quart. J. Roy. Meteor. Soc. 104 (1978), 31–38, [DOI:10.1002/qj.49710443903](https://doi.org/10.1002/qj.49710443903)
- J. E. Martin, Mid-Latitude Atmospheric Dynamics: A First Course, Wiley (2006), Section 6.4
