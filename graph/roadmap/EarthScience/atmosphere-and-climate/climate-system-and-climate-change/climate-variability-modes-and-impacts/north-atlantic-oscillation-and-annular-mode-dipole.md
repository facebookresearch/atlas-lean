# North Atlantic Oscillation and annular-mode geostrophic jet index

A standardized two-center sea-level pressure difference between midlatitude and subpolar centers is a proxy for the North Atlantic Oscillation and the annular modes; for this proxy, geostrophic balance identifies a positive index with stronger mean westerly flow between the centers, in either hemisphere.

**Definition (pressure-difference dipole index).** Let $p_{\mathrm{mid}}(t)$ and $p_{\mathrm{sub}}(t)$ be time series of sea-level pressure at a midlatitude center and a subpolar center on the same meridional transect (or zonal means at two fixed latitudes) in one hemisphere, with the midlatitude center on the equatorward side. Denote their anomalies from the base-period calendar-month climatology by $p'_{\mathrm{mid}}$ and $p'_{\mathrm{sub}}$, and let $s > 0$ be the base-period standard deviation of $p'_{\mathrm{mid}} - p'_{\mathrm{sub}}$, assumed nonzero. The dipole index is defined by

$$
I(t) = \frac{p'_{\mathrm{mid}}(t) - p'_{\mathrm{sub}}(t)}{s} .
$$

It is a simple proxy for the named modes. For the North Atlantic Oscillation the centers are near the Azores or Iberia and Iceland; Hurrell's station index differences the two separately normalized anomalies, $p'_{\mathrm{mid}}/s_{\mathrm{mid}} - p'_{\mathrm{sub}}/s_{\mathrm{sub}}$, which has the sign of $I$ whenever $s_{\mathrm{mid}} = s_{\mathrm{sub}}$ but can differ from it otherwise, since subpolar pressure is usually more variable. For the Northern and Southern Annular Modes, Thompson and Wallace define the index as the standardized principal component of the leading empirical orthogonal function of extratropical sea-level pressure (with corresponding geopotential-height and zonal-wind formulations), whose loading has this dipole shape but which also responds to pressure anomalies away from the two centers; the zonal-mean $I$ between about $40^\circ$ and $65^\circ$ latitude is a simpler proxy for it.

**Geostrophic interpretation.** Under $f$-plane [geostrophic balance](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md) with constant Coriolis parameter $f_0 \ne 0$ and reference density $\rho_0 > 0$ across the band between the two centers, which are separated by a meridional distance $L > 0$ (axes east, north, up), the meridionally averaged zonal geostrophic wind $\bar{u}_g$ across the band and its anomaly satisfy

$$
\bar{u}_g = \frac{p_{\mathrm{mid}} - p_{\mathrm{sub}}}{\rho_0\,|f_0|\,L}, \qquad \bar{u}'_g = \frac{s}{\rho_0\,|f_0|\,L}\,I,
$$

so for this index the anomalous band-mean westerly wind has the sign of $I$ in both hemispheres. Indeed, geostrophy gives $u_g = -\rho_0^{-1}f_0^{-1}\,\partial p/\partial y$ with $y$ northward, whose band mean is $-(p_N - p_S)/(\rho_0 f_0 L)$ for the northern and southern edge pressures; the subpolar center is the north edge when $f_0 > 0$ and the south edge when $f_0 < 0$, and both cases give the stated expression.

Scope: the identity applies to the specific index $I$, not for every named index or EOF projection. The $f$-plane step neglects the variation of $f$ across about $25^\circ$ of latitude and ageostrophic flow, and the index describes the surface wind of the eddy-driven jet, not its upper-level structure.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

- [Off the equator, geostrophic balance determines the velocity](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Sources

- J. W. Hurrell, Decadal Trends in the North Atlantic Oscillation: Regional Temperatures and Precipitation, Science 269 (1995), 676–679, [DOI:10.1126/science.269.5224.676](https://doi.org/10.1126/science.269.5224.676)
- D. W. J. Thompson and J. M. Wallace, Annular Modes in the Extratropical Circulation. Part I: Month-to-Month Variability, J. Climate 13 (2000), 1000–1016, [DOI:10.1175/1520-0442(2000)013<1000:AMITEC>2.0.CO;2](https://doi.org/10.1175/1520-0442%282000%29013%3C1000:AMITEC%3E2.0.CO;2)
