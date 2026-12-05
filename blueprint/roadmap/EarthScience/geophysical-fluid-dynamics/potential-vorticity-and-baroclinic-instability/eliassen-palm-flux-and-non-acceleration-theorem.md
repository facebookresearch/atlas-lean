# Eliassen–Palm flux and the Charney–Drazin non-acceleration theorem

In the Transformed Eulerian Mean formulation of quasi-geostrophic dynamics, the eddy forcing of the zonal-mean flow equals the divergence of the Eliassen–Palm flux, which vanishes identically for steady, linear, conservative, non-resonant waves.

Let $f_0 \in \mathbb{R} \setminus \{0\}$ and $N \in C^1([0, H])$ be strictly positive, and decompose fields in the [3D QGPV system](quasi-geostrophic-potential-vorticity-equation.md) into zonal means $\overline{(\cdot)}$ and periodic zonal perturbations $(\cdot)'$ with geostrophic velocity $(u', v') = (-\psi'_y, \psi'_x)$ and buoyancy $b' = f_0 \psi'_z$. Define the **Eliassen–Palm (EP) flux vector** $\mathbf{F} = (0, F^{(y)}, F^{(z)})$ and the residual meridional circulation $(\bar{v}^*, \bar{w}^*)$ by

$$
F^{(y)} = -\overline{u' v'}, \qquad F^{(z)} = \frac{f_0}{N(z)^2}\overline{v' b'}, \qquad \bar{v}^* = \bar{v} - \frac{\partial}{\partial z}\!\left(\frac{\overline{v' b'}}{N(z)^2}\right), \qquad \bar{w}^* = \bar{w} + \frac{\partial}{\partial y}\!\left(\frac{\overline{v' b'}}{N(z)^2}\right).
$$

**Taylor–Bretherton / EP divergence identity.** For smooth zonally periodic perturbations, the meridional eddy potential-vorticity flux equals the divergence of the EP flux:

$$
\overline{v' q'} = \nabla \cdot \mathbf{F} = -\frac{\partial}{\partial y}\overline{u' v'} + \frac{\partial}{\partial z}\!\left(\frac{f_0}{N(z)^2}\overline{v' b'}\right),
$$

so the inviscid adiabatic Transformed Eulerian Mean zonal-momentum equation reads $\partial_t \bar{u} - f_0 \bar{v}^* = \nabla \cdot \mathbf{F}$.

**Charney–Drazin non-acceleration theorem.** For small-amplitude linear waves propagating on a steady zonal flow $\bar{u}(y, z)$ with $\bar{q}_y \neq 0$, wave-activity density $A = \overline{(q')^2}/(2\bar{q}_y)$ satisfies the generalized EP conservation law $\partial_t A + \nabla \cdot \mathbf{F} = 0$ in the absence of dissipation, diabatic heating, and critical layers ($\bar{u} - c \neq 0$). Consequently, for steady waves ($\partial_t A = 0$), $\nabla \cdot \mathbf{F} = 0$, the eddy forcing vanishes, and $\partial_t \bar{u} = 0$ with zero residual circulation $(\bar{v}^*, \bar{w}^*) = (0, 0)$ under homogeneous boundary conditions.

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Thermal wind from hydrostatic and geostrophic balance](../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Thermal wind from hydrostatic and geostrophic balance](../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Sources

- D. G. Andrews and M. E. McIntyre, *Planetary waves in horizontal and vertical shear: The generalized Eliassen–Palm relation and the mean zonal acceleration*, J. Atmos. Sci. 33(11) (1976), 2031–2048, [DOI:10.1175/1520-0469(1976)033<2031:PWIHAV>2.0.CO;2](https://doi.org/10.1175/1520-0469(1976)033<2031:PWIHAV>2.0.CO;2).
- J. G. Charney and P. G. Drazin, *Propagation of planetary-scale disturbances from the lower into the upper atmosphere*, J. Geophys. Res. 66(1) (1961), 83–109, [DOI:10.1029/JZ066i001p00083](https://doi.org/10.1029/JZ066i001p00083).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 10.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
