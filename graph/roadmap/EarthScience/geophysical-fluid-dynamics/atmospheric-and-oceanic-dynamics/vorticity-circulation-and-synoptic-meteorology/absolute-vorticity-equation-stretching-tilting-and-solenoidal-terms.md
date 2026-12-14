# Vertical absolute vorticity equation: stretching, tilting, and solenoidal generation

Taking the vertical component of the curl of the frictionless horizontal momentum equations in height coordinates gives the evolution of absolute vertical vorticity $\zeta + f$: it changes following the flow only through stretching by horizontal convergence, tilting of horizontal vorticity, and baroclinic solenoids.

On a tangent plane with $x$ eastward, $y$ northward and $z$ upward, let $f = f(y) \in C^1$, let $\rho > 0$, $p$ and the velocity $(u, v, w)$ be $C^2$, and let the traditional frictionless horizontal momentum equations hold:

$$
\frac{Du}{Dt} - fv = -\frac{1}{\rho}\frac{\partial p}{\partial x}, \qquad \frac{Dv}{Dt} + fu = -\frac{1}{\rho}\frac{\partial p}{\partial y}, \qquad \frac{D}{Dt} = \partial_t + u\partial_x + v\partial_y + w\partial_z.
$$

Let $\zeta = \partial_xv - \partial_yu$. Then

$$
\frac{D(\zeta + f)}{Dt} = -(\zeta + f)\left(\frac{\partial u}{\partial x} + \frac{\partial v}{\partial y}\right) - \left(\frac{\partial w}{\partial x}\frac{\partial v}{\partial z} - \frac{\partial w}{\partial y}\frac{\partial u}{\partial z}\right) + \frac{1}{\rho^2}\left(\frac{\partial\rho}{\partial x}\frac{\partial p}{\partial y} - \frac{\partial\rho}{\partial y}\frac{\partial p}{\partial x}\right).
$$

The three terms are the **stretching** (divergence) term, the **tilting** (twisting) term and the **solenoidal** term $\rho^{-2}(\nabla_h\rho\times\nabla_hp)\cdot\mathbf{k}$. Here $Df/Dt = v\,df/dy = \beta v$ on a beta-plane. The solenoidal term vanishes when density is a function of pressure alone, and the tilting term vanishes when $w$ is horizontally uniform or the horizontal wind is independent of height.

## Depends on

- [Thin-atmosphere primitive equations and traditional Coriolis approximation](../rotating-equations-and-balanced-winds/thin-atmosphere-primitive-equations-and-traditional-approximation.md)
- [Kelvin's circulation theorem](../../../../Physics/fluid-mechanics/rotational-fluid-motion/kelvin-s-circulation-theorem.md)

## Proof depends on

- [Thin-atmosphere primitive equations and traditional Coriolis approximation](../rotating-equations-and-balanced-winds/thin-atmosphere-primitive-equations-and-traditional-approximation.md)

## Expansion

Subtract $\partial_y$ of the zonal equation from $\partial_x$ of the meridional equation. The advective terms give $D\zeta/Dt + (\partial_xu + \partial_yv)\zeta + (\partial_xw\,\partial_zv - \partial_yw\,\partial_zu)$, the Coriolis terms give $f(\partial_xu + \partial_yv) + v\,df/dy$, and the pressure terms give the solenoid.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 4.3, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
