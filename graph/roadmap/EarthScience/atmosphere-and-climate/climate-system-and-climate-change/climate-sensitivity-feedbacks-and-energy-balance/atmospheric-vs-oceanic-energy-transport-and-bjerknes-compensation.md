# Atmospheric–oceanic heat transport partition and Bjerknes compensation

The total poleward energy transport splits into an atmospheric part and an oceanic part; whenever top-of-atmosphere net radiation and energy storage are unchanged at every latitude, any change in one part is exactly offset by an opposite change in the other, which is Bjerknes compensation.

Let $R_E > 0$ be the Earth's radius, $R_{\mathrm{TOA}}(\varphi, t)$ the zonal-mean net downward top-of-atmosphere radiation and $\partial_t\mathcal{E}(\varphi, t)$ the zonal-mean tendency of column energy storage (atmosphere, ocean, land and ice) per unit area, both continuous in latitude $\varphi \in [-\pi/2, \pi/2]$. Define the northward atmospheric and oceanic transports across the latitude circle $\varphi$ by

$$
H_A(\varphi) = \oint\!\int_0^{p_s}\Bigl(h + \tfrac{1}{2}|\mathbf{v}|^2\Bigr)\,v\,\frac{dp}{g}\,dl, \qquad H_O(\varphi) = \oint\!\int_{-D}^{0}\rho_0 c_p\,\theta\,v\,dz\,dl,
$$

where $h = c_pT + gz + L_vq$ is the [moist static energy](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md), $v$ the northward velocity, $\theta$ the ocean potential temperature, $\rho_0 c_p > 0$ the ocean volumetric heat capacity (a Boussinesq sensible-heat transport), $g > 0$ gravity, and $\oint dl$ the integral along the latitude circle; the atmospheric flux is idealized moist enthalpy plus potential and kinetic energy. Assume the boundaries of every polar cap are crossed only by radiation at the top of the atmosphere and by these two horizontal fluxes (land and ice transport neglected, ocean mass flux across each section zero so that $H_O$ does not depend on the temperature reference).

**Theorem.** Then energy conservation in the cap south of $\varphi$ gives

$$
H_A(\varphi, t) + H_O(\varphi, t) = H(\varphi, t) := 2\pi R_E^2\int_{-\pi/2}^{\varphi}\bigl(R_{\mathrm{TOA}} - \partial_t\mathcal{E}\bigr)(\varphi', t)\cos\varphi'\,d\varphi' ,
$$

which reduces to the [steady radiative transport](poleward-meridional-heat-transport-from-toa-radiation.md) when $\partial_t\mathcal{E} = 0$. Consequently, for any two states whose $R_{\mathrm{TOA}} - \partial_t\mathcal{E}$ agree at every latitude,

$$
\Delta H_A(\varphi) = -\Delta H_O(\varphi) \qquad \text{for every } \varphi,
$$

so an anomaly in oceanic transport (for example from a change in the Atlantic overturning) must be balanced by an equal and opposite anomaly in atmospheric transport. More generally, the compensation ratio satisfies $-\Delta H_A/\Delta H_O = 1 - \Delta H/\Delta H_O$ wherever $\Delta H_O \ne 0$, so its signed shortfall from perfect compensation is $1 - (-\Delta H_A/\Delta H_O) = \Delta H/\Delta H_O$, the change in cap-integrated radiation minus storage normalized by $\Delta H_O$; it does not distinguish radiation from storage, nor identify a local change.

Proof sketch: integrate the column energy budget $\partial_t\mathcal{E} = R_{\mathrm{TOA}} - \nabla\cdot(\text{horizontal fluxes})$ over the cap south of $\varphi$; by the divergence theorem the flux integral is the transport across its edge, and the area element is $2\pi R_E^2\cos\varphi\,d\varphi$ after zonal averaging. Differencing two states removes the identical right side.

Scope: perfect compensation is an idealization; in climate models it is partial, because a shift in ocean heat transport changes sea-surface temperature and hence top-of-atmosphere radiation through local feedbacks, as Shaffrey and Sutton analyze on decadal timescales. The theorem identifies exactly which terms must change when compensation fails.

## Depends on

- [Poleward meridional energy transport from the top-of-atmosphere radiation budget](poleward-meridional-heat-transport-from-toa-radiation.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)

## Proof depends on

None.

## Sources

- J. Bjerknes, Atlantic Air-Sea Interaction, Adv. Geophys. 10 (1964), 1–82, [DOI:10.1016/S0065-2687(08)60005-9](https://doi.org/10.1016/S0065-2687%2808%2960005-9)
- L. Shaffrey and R. Sutton, Bjerknes Compensation and the Decadal Variability of the Energy Transports in a Coupled Climate Model, J. Climate 19 (2006), 1167–1181, [DOI:10.1175/JCLI3652.1](https://doi.org/10.1175/JCLI3652.1)
