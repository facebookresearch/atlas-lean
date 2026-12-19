# Advective–diffusive thermocline depth and overturning scaling

Balancing upwelling $w\,\partial T/\partial z$ against diapycnal diffusion $\kappa\,\partial^2T/\partial z^2$ and closing the horizontal flow with thermal wind gives the advective–diffusive thermocline depth $D \sim (\kappa fL^2/g')^{1/3}$, with $g' = g\Delta\rho/\rho_0$, and an overturning transport scaling as $\kappa^{2/3}$.

Let $\kappa > 0$ be a constant diapycnal diffusivity, $f > 0$, basin scale $L > 0$, and $g' = g\Delta\rho/\rho_0 > 0$ with $\Delta\rho > 0$ the horizontal surface density contrast across the basin. Here $A \sim B$ means equality up to a dimensionless factor of order one.

**Exact vertical balance.** For constant upwelling $w > 0$, the equation $wT_z = \kappa T_{zz}$ on $z \le 0$ has the general solution $T = c_1 + c_2e^{wz/\kappa}$. Its solutions with $T(0) = T_s$ and $\lim_{z\to-\infty}T(z) = T_{\mathrm{deep}}$ reduce to the unique profile

$$
T(z) = T_{\mathrm{deep}} + (T_s - T_{\mathrm{deep}})\,e^{wz/\kappa},
$$

of e-folding depth $\kappa/w$; boundedness alone does not fix $c_1$.

**Scaling.** Suppose a thermocline of depth $D$, vertical velocity scale $W$ and horizontal velocity scale $U$ satisfies the advective–diffusive balance $W \sim \kappa/D$, thermal wind $fU/D \sim g'/L$ and continuity $W/D \sim U/L$. Then

$$
D \sim \left(\frac{\kappa fL^2}{g'}\right)^{1/3}, \qquad \Psi \sim WL^2 \sim \kappa^{2/3}L^{4/3}\left(\frac{g'}{f}\right)^{1/3},
$$

so at fixed $f$, $L$ and $g'$ the depth scales as $\kappa^{1/3}$ and the overturning volume transport $\Psi$ as $\kappa^{2/3}$. Bryan's ocean-model experiments tested this sensitivity to the vertical diffusivity.

## Depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Expansion

Continuity and thermal wind give $W \sim UD/L \sim g'D^2/(fL^2)$; equating with $W \sim \kappa/D$ gives $D^3 \sim \kappa fL^2/g'$, and $\Psi \sim WL^2 \sim \kappa L^2/D$. In the exact balance the limit condition gives $c_1 = T_{\mathrm{deep}}$, since $e^{wz/\kappa} \to 0$ as $z \to -\infty$, and $T(0) = T_s$ gives $c_2$.

## Sources

- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Sections 21.2–21.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- F. Bryan, Parameter Sensitivity of Primitive Equation Ocean General Circulation Models, J. Phys. Oceanogr. 17 (1987), 970–985, [DOI:10.1175/1520-0485(1987)017<0970:PSOPEO>2.0.CO;2](https://doi.org/10.1175/1520-0485%281987%29017%3C0970:PSOPEO%3E2.0.CO;2)
