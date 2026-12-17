# Charney–Stern–Pedlosky necessary condition for baroclinic instability

A zonal quasi-geostrophic shear flow between flat rigid lids can admit an exponentially growing normal mode only if the interior meridional potential-vorticity gradient and the signed vertical boundary shears do not all vanish and do not all share the same sign.

Let $L_y, H > 0$, $f_0 \in \mathbb{R} \setminus \{0\}$, $\beta \in \mathbb{R}$, and let $N \in C^1([0, H])$ be strictly positive. Consider a zonal basic flow $U \in C^2([0, L_y] \times [0, H])$ with meridional [QGPV](quasi-geostrophic-potential-vorticity-equation.md) gradient

$$
\bar{q}_y(y, z) = \beta - \frac{\partial^2 U}{\partial y^2} - \frac{\partial}{\partial z}\!\left(\frac{f_0^2}{N(z)^2}\frac{\partial U}{\partial z}\right).
$$

Linearize the [3D QGPV system](quasi-geostrophic-potential-vorticity-equation.md) about $U(y, z)$ for a nontrivial normal mode with zonal wavenumber $k > 0$, complex phase speed $c \in \mathbb{C}$, and amplitude $\hat{\psi} \in C^2([0, L_y] \times [0, H]; \mathbb{C})$ vanishing at $y = 0$ and $y = L_y$:

$$
\psi'(x, y, z, t) = \operatorname{Re}\!\left(\hat{\psi}(y, z)\,e^{ik(x - ct)}\right),
$$

which obeys

$$
(U - c)\!\left(\hat{\psi}_{yy} - k^2\hat{\psi} + \frac{\partial}{\partial z}\!\left(\frac{f_0^2}{N^2}\hat{\psi}_z\right)\right) + \bar{q}_y \hat{\psi} = 0,
$$

with linearized boundary buoyancy conditions $(U - c)\hat{\psi}_z - U_z \hat{\psi} = 0$ on $z \in \{0, H\}$.

If $\operatorname{Im}(c) \neq 0$, then multiplying by $\hat{\psi}^*/(U - c)$, integrating by parts over $[0, L_y] \times [0, H]$, and taking the imaginary part yields the **Charney–Stern–Pedlosky identity**:

$$
\int_0^H \int_0^{L_y} \frac{\bar{q}_y\,|\hat{\psi}|^2}{|U - c|^2}\,dy\,dz + \int_0^{L_y} \left.\frac{f_0^2\,U_z\,|\hat{\psi}|^2}{N^2\,|U - c|^2}\right|_{z=H} dy - \int_0^{L_y} \left.\frac{f_0^2\,U_z\,|\hat{\psi}|^2}{N^2\,|U - c|^2}\right|_{z=0} dy = 0.
$$

Consequently, an exponentially growing mode ($\operatorname{Im}(c) > 0$) requires that the three quantities $\bar{q}_y$ on $(0, L_y) \times (0, H)$, $+U_z$ on $z = H$, and $-U_z$ on $z = 0$ cannot all have the same sign (or all vanish identically). When $U_z \equiv 0$ and $\beta = 0$, this reduces to [Rayleigh's inflection-point criterion](../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md).

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Rayleigh's inflection-point criterion](../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)

## Proof depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Rayleigh's inflection-point criterion](../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)

## Sources

- J. G. Charney and M. E. Stern, *On the stability of internal baroclinic jets in a rotating atmosphere*, J. Atmos. Sci. 19(2) (1962), 159–172, Section 3, [DOI:10.1175/1520-0469(1962)019<0159:OTSOIB>2.0.CO;2](https://doi.org/10.1175/1520-0469(1962)019<0159:OTSOIB>2.0.CO;2).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 7.3, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 9.4, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
