# Hide's non-superrotation theorem

In a steady axisymmetric viscous flow on a rotating planet, absolute angular momentum obeys an elliptic equation with no zeroth-order term, so it cannot have a strict interior maximum. Equatorial superrotation therefore requires non-axisymmetric eddy momentum transport.

Consider a Boussinesq fluid with constant kinematic viscosity $\nu>0$ on a planet rotating with angular velocity $\Omega$ about the $z$-axis. Use cylindrical coordinates $(s,\lambda,z)$, where $s>0$ is the distance from the axis. Let the zonal velocity relative to the planet be $u$. The absolute angular momentum per unit mass is

$$
M=s\,(\Omega s+u).
$$

Let $D$ be a connected open set in the meridional half-plane $\{(s,z):s>0\}$ occupied by fluid. Assume the flow is steady with locally bounded meridional velocity $\mathbf{v}_m=(v_s,v_z)$, $M\in C^2(D)\cap C(\overline{D})$, and

$$
\mathbf{v}_m\cdot\nabla M=\nu\Big(\frac{\partial^2M}{\partial s^2}-\frac{1}{s}\frac{\partial M}{\partial s}+\frac{\partial^2M}{\partial z^2}\Big)+\mathcal{S}.
$$

Here the viscous term is the exact axisymmetric Navier–Stokes torque $\nabla\cdot\big(\nu s^2\nabla(M/s^2)\big)$, which vanishes for solid-body rotation. $\mathcal{S}$ is the torque per unit mass from non-axisymmetric eddies; $\mathcal{S}\equiv0$ for an axisymmetric flow. Pressure gradients and radial gravity exert no zonal torque.

1. (Maximum principle.) If $\mathcal{S}\equiv0$, then $M$ has no strict local maximum in $D$. If $M$ attains a local maximum at an interior point, then $M$ is constant on a neighborhood of that point. On every bounded subdomain, the maximum of $M$ over the closure is attained on the boundary.

2. (Eddies are necessary.) If $p\in D$ is a strict local maximum of $M$ with negative-definite Hessian, then $\mathcal{S}(p)>0$. An interior angular-momentum maximum can be maintained only by convergence of eddy angular-momentum flux.

3. (No superrotation.) Suppose $\mathcal{S}\equiv0$, $D$ is bounded, and $M\le\Omega a^2$ on $\partial D$. This holds, for example, when the fluid touches the planet's surface of radius $a$ with no slip ($M=\Omega s^2\le\Omega a^2$ there) and $M\le\Omega a^2$ on the remaining boundary. Then $M<\Omega a^2$ throughout $D$ unless $M$ is constant. In particular, at the equatorial point at distance $s>a$ from the axis,

    $$
    u\le\Omega\,\frac{a^2-s^2}{s}<0,
    $$

    so the axisymmetric circulation cannot superrotate there.

## Depends on

- [Angular-momentum-conserving potential-temperature profile of a Hadley cell](../hadley-circulation/axisymmetric-angular-momentum-thermal-wind.md)

## Proof depends on

- [Angular-momentum-conserving potential-temperature profile of a Hadley cell](../hadley-circulation/axisymmetric-angular-momentum-thermal-wind.md)

## Sources

- R. Hide, Dynamics of the atmospheres of the major planets with an appendix on the viscous boundary layer at the rigid bounding surface of an electrically-conducting rotating fluid in the presence of a magnetic field, *Journal of the Atmospheric Sciences* 26 (1969), no. 5, pp. 841-853, [DOI:10.1175/1520-0469(1969)026<0841:dotaot>2.0.co;2](https://doi.org/10.1175/1520-0469(1969)026<0841:dotaot>2.0.co;2), at the section of the main text (not the appendix) on the angular-momentum theorem for axisymmetric viscous flow, for items 1-3 (not read; unverified).
