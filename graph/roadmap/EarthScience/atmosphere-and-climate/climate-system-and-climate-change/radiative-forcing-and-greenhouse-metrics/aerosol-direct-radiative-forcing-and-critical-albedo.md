# Optically thin aerosol direct radiative forcing and critical single-scattering albedo

For an optically thin aerosol layer over a reflecting surface, the first-order change in clear-sky net shortwave flux at the top of the atmosphere changes sign at an explicit critical single-scattering albedo: the layer cools when its single-scattering albedo exceeds this value and warms when it falls below.

Let $S > 0$ be the incident shortwave flux at the top of the atmosphere (for a global and diurnal mean, the [global mean solar input](../../global-mean-solar-input/global-mean-solar-input-eq.md) $S_0/4$), $T_{\mathrm{at}} \in (0, 1]$ the shortwave transmittance of the atmosphere above the aerosol layer, $A_c \in [0, 1)$ the cloud fraction, and $R_s \in [0, 1]$ the albedo of the underlying surface. The aerosol layer has [optical depth](../../optical-depth-and-transmission/optical-depth.md) $\delta > 0$, single-scattering albedo $\omega \in (0, 1]$, and upscatter fraction $\beta \in (0, 1]$ (the fraction of light scattered by the layer into the upward hemisphere, at the layer itself, before any attenuation above it).

Model assumptions: the layer is horizontally homogeneous and lies in the clear-sky fraction $1 - A_c$ only (cloudy areas receive no aerosol forcing); to first order in $\delta$ it reflects $r = \omega\beta\delta$, absorbs $a_{\mathrm{abs}} = (1 - \omega)\delta$ and transmits $t = 1 - r - a_{\mathrm{abs}}$ (from $e^{-\delta} = 1 - \delta + O(\delta^2)$); and the surface reflects isotropically, with multiple reflections between surface and layer summed geometrically. The combined albedo of layer and surface is then

$$
R(\delta) = r + \frac{t^2 R_s}{1 - r R_s} = R_s + \delta\,\bigl[\omega\beta(1 - R_s)^2 - 2(1 - \omega)R_s\bigr] + O(\delta^2) \qquad (\delta \to 0^+).
$$

**Theorem.** Then the direct radiative forcing $\Delta F(\delta) = -S\,T_{\mathrm{at}}^2(1 - A_c)\,\bigl(R(\delta) - R_s\bigr)$ satisfies

$$
\Delta F(\delta) = -S\,T_{\mathrm{at}}^2\,(1 - A_c)\,\delta\,\Phi(\omega) + O(\delta^2), \qquad \Phi(\omega) = \omega\beta(1 - R_s)^2 - 2(1 - \omega)R_s .
$$

The coefficient $\Phi$ is affine in $\omega$ with slope $\beta(1 - R_s)^2 + 2R_s > 0$ for every $R_s \in [0, 1]$, and vanishes exactly at the critical single-scattering albedo

$$
\omega_{\mathrm{crit}} = \frac{2R_s}{2R_s + \beta(1 - R_s)^2} \in [0, 1].
$$

Consequently, for all sufficiently small $\delta > 0$, the aerosol layer cools ($\Delta F < 0$) if $\omega > \omega_{\mathrm{crit}}$ and warms ($\Delta F > 0$) if $\omega < \omega_{\mathrm{crit}}$; at $\omega = \omega_{\mathrm{crit}}$ the first-order forcing vanishes, and the sign, if any, is set by higher-order terms, which can vanish identically (a conservative layer, $\omega = 1$, over a perfectly reflecting surface leaves $R \equiv 1$).

Endpoint cases: over a black surface ($R_s = 0$) one has $\omega_{\mathrm{crit}} = 0$, so every aerosol with $\omega > 0$ cools; over a perfectly reflecting surface ($R_s = 1$) one has $\omega_{\mathrm{crit}} = 1$, so every absorbing aerosol ($\omega < 1$) warms. For $R_s \in (0, 1]$, $\omega_{\mathrm{crit}} = \bigl(1 + \beta(1 - R_s)^2/(2R_s)\bigr)^{-1}$ is strictly increasing in $R_s$, which is why the same absorbing aerosol (for example soot-containing haze) can cool over dark ocean and warm over snow or ice. Absorbing aerosol above bright cloud tops behaves analogously, but that configuration lies outside this page's assumption that cloudy areas receive no aerosol forcing and needs a separate above-cloud model.

The factor $T_{\mathrm{at}}^2$ accounts for attenuation on the downward and upward paths through the overlying atmosphere. The expansion of $R(\delta)$ follows from $t^2 = 1 - 2r - 2a_{\mathrm{abs}} + O(\delta^2)$ and $(1 - rR_s)^{-1} = 1 + rR_s + O(\delta^2)$; the sign statements follow because $S T_{\mathrm{at}}^2 (1 - A_c) > 0$.

## Depends on

- [Global mean solar input is a quarter of the solar constant](../../global-mean-solar-input/global-mean-solar-input-eq.md)
- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)

## Proof depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)

## Sources

- P. Chýlek and J. A. Coakley Jr., Aerosols and Climate, Science 183 (1974), 75–77, [DOI:10.1126/science.183.4120.75](https://doi.org/10.1126/science.183.4120.75)
- J. M. Haywood and K. P. Shine, The effect of anthropogenic sulfate and soot aerosol on the clear sky planetary radiation budget, Geophys. Res. Lett. 22 (1995), 603–606, [DOI:10.1029/95GL00075](https://doi.org/10.1029/95GL00075)
