# Emanuel maximum potential intensity of tropical cyclones

In Emanuel's steady, balanced, slantwise-neutral tropical-cyclone model, the maximum gradient wind is fixed by the ratio of surface exchange coefficients, a Carnot efficiency, and the air–sea enthalpy disequilibrium.

Consider a steady axisymmetric vortex on an $f$-plane over an ocean with sea-surface temperature $T_s$. Use radius $r$, azimuthal gradient wind $v$, absolute angular momentum $M=rv+\tfrac12fr^2$, moist entropy $s$, and specific moist enthalpy $k=c_pT+L_vq_v$. Let $s_0^*$ and $k_0^*$ be the saturation values at temperature $T_s$ and the surface pressure. Assume:

1. (Free troposphere.) Above a boundary layer, the flow is inviscid, hydrostatic and in gradient-wind balance. It conserves $M$ and the saturation moist entropy $s^*$ along streamlines, and it is slantwise neutral: $s^*$ is constant on each surface of constant $M$. Each such surface rises from the boundary-layer top, at radius $r_b$ and temperature $T_b$, to an outflow at temperature $T_o$, where $M/r^2$ is negligible compared with its eyewall value. Integrating the thermal wind along these surfaces gives

    $$
    \frac{M}{r_b^2}=-(T_b-T_o)\frac{ds^*}{dM}.
    $$

2. (Boundary layer.) The boundary layer is steady and well mixed, with entropy $s_b$ equal to the $s^*$ of the overlying $M$-surface. Its budgets of $M$ and $s$ balance radial advection against the bulk surface fluxes $\rho C_D|\mathbf{V}|r v$ (torque) and $\rho C_k|\mathbf{V}|(s_0^*-s_b)$ (entropy), with exchange coefficients $C_D,C_k>0$. Hence

    $$
    \frac{ds_b}{dM}=-\frac{C_k(s_0^*-s_b)}{C_D\,r\,v}.
    $$

3. (Scale assumptions.) At the radius of maximum wind $r_m$, $fr_m\ll v$, so $M\approx r_mv$. Also $T_b=T_s$, and $T_s(s_0^*-s_b)=k_0^*-k_b$ to leading order.

Then the maximum gradient wind $V_{\max}=v(r_m)$ satisfies

$$
V_{\max}^2=\frac{C_k}{C_D}\,(T_s-T_o)\,(s_0^*-s_b)=\frac{C_k}{C_D}\,\frac{T_s-T_o}{T_s}\,(k_0^*-k_b).
$$

The factor $(T_s-T_o)/T_s$ is the Carnot efficiency of a heat engine running between the ocean and the outflow. If frictional dissipative heating in the boundary layer is returned to the inflow as an enthalpy source (Bister and Emanuel), the denominator $T_s$ is replaced by $T_o$:

$$
V_{\max}^2=\frac{C_k}{C_D}\,\frac{T_s-T_o}{T_o}\,(k_0^*-k_b).
$$

## Depends on

- [Moist static energy conservation along hydrostatic adiabatic ascent](../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)
- [Angular-momentum-conserving potential-temperature profile of a Hadley cell](../hadley-circulation/axisymmetric-angular-momentum-thermal-wind.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

- [Angular-momentum-conserving potential-temperature profile of a Hadley cell](../hadley-circulation/axisymmetric-angular-momentum-thermal-wind.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)

## Sources

- K. A. Emanuel, An air–sea interaction theory for tropical cyclones. Part I: Steady-state maintenance, *Journal of the Atmospheric Sciences* 43 (1986), no. 6, pp. 585-605, [DOI:10.1175/1520-0469(1986)043<0585:aasitf>2.0.co;2](https://doi.org/10.1175/1520-0469(1986)043<0585:aasitf>2.0.co;2), at the section that derives the maximum wind of the steady model from the boundary-layer and free-tropospheric balances, for assumptions 1-3 and the first formula for $V_{\max}^2$ (not read; unverified).
- M. Bister and K. A. Emanuel, Dissipative heating and hurricane intensity, *Meteorology and Atmospheric Physics* 65 (1998), no. 3-4, pp. 233-240, [DOI:10.1007/bf01030791](https://doi.org/10.1007/bf01030791), at the section that adds dissipative heating to the potential-intensity derivation, for the second formula for $V_{\max}^2$ (not read; unverified).
