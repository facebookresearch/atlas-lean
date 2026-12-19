# Walker circulation and the Southern Oscillation Index

The Walker circulation is defined as the zonal–vertical overturning of the equatorial Pacific atmosphere, described by a mass streamfunction with ascent over the warm west and descent over the cool east; the Southern Oscillation Index is the standardized Tahiti-minus-Darwin sea-level pressure anomaly measuring its strength.

**Walker streamfunction.** Let $x \in [x_W, x_E]$ be longitude distance across the equatorial Pacific (eastward positive), $p \in [0, p_s]$ pressure, and denote by $\bar{u}(x, p)$ and $\bar{\omega}(x, p)$ the zonal wind and pressure velocity averaged over a fixed equatorial latitude band. Assume $\bar{u}$ and $\bar{\omega}$ are continuously differentiable, the band-averaged meridional mass flux across the band edges is negligible, so that band-averaged mass continuity reads $\partial\bar{u}/\partial x + \partial\bar{\omega}/\partial p = 0$, and the top $p = 0$ is a material lid, $\bar{\omega}(x, 0) = 0$. With $g > 0$, the Walker mass streamfunction $\psi$ (per unit band width) is defined by $\psi(x, p) = g^{-1}\int_0^p \bar{u}(x, p')\,dp'$, which satisfies

$$
\frac{\partial\psi}{\partial p} = \frac{\bar{u}}{g}, \qquad \frac{\partial\psi}{\partial x} = -\frac{\bar{\omega}}{g}, \qquad \psi(x, 0) = 0,
$$

the first relation by construction and the second because $\partial_x\psi = g^{-1}\int_0^p\partial_x\bar{u}\,dp' = -g^{-1}\int_0^p\partial_{p'}\bar{\omega}\,dp' = -\bar{\omega}(x, p)/g$, using continuity and the lid condition. The climatological Walker cell has $\bar{u} < 0$ (easterly trade winds) near the surface of the central Pacific, $\bar{\omega} < 0$ (ascent) over the western warm pool and $\bar{\omega} > 0$ (descent) over the cold eastern tongue, with westerly return flow aloft. Its surface branch is driven by the east–west sea-surface temperature contrast through the associated sea-level pressure gradient: high pressure over the cool east, low pressure over the warm west.

**Southern Oscillation Index.** Let $P_T(t)$ and $P_D(t)$ be monthly mean sea-level pressures at Tahiti and Darwin, and $\overline{P}_T(m)$, $\overline{P}_D(m)$ their means for calendar month $m$ over a fixed base period. Denote the anomalies by $P'_T(t) = P_T(t) - \overline{P}_T(m(t))$ and $P'_D(t) = P_D(t) - \overline{P}_D(m(t))$, and let $s_T, s_D$ be the standard deviations of these deseasonalized anomalies over the base period, assumed positive (a record that is nonconstant but purely seasonal would give zero). With the standardized difference $d(t) = P'_T(t)/s_T - P'_D(t)/s_D$ and its base-period standard deviation $s_d$, also assumed positive (it vanishes if the two standardized series coincide), the Southern Oscillation Index is

$$
\mathrm{SOI}(t) = \frac{d(t)}{s_d} .
$$

Sign convention: $\mathrm{SOI} > 0$ means that Tahiti's pressure anomaly is high relative to Darwin's in standardized units. It is a statistical proxy, not a deterministic statement about the raw gradient: with $s_T = 1$, $s_D = 3$, $P'_T = 1$ and $P'_D = 2$, the index is positive although the raw anomaly difference is negative. Statistically, positive values accompany a strengthened zonal pressure gradient, stronger trade winds and a stronger Walker cell (La Niña conditions), and negative values a weakened gradient and trades (El Niño conditions). In the [Bjerknes feedback](../../../geophysical-fluid-dynamics/tropical-coupled-dynamics-and-enso/bjerknes-positive-ocean-atmosphere-feedback.md) the wind-stress anomaly $\tau_x$ (positive eastward, that is, weakened trades) is accordingly anticorrelated with the SOI.

Scope: Trenberth shows that the two station series share a common large-scale signal but also carry local noise, which differencing and averaging over several months reduce; the station index measures the surface pressure seesaw and is only a proxy for the full three-dimensional overturning.

## Depends on

- [Bjerknes positive ocean–atmosphere feedback in the equatorial Pacific](../../../geophysical-fluid-dynamics/tropical-coupled-dynamics-and-enso/bjerknes-positive-ocean-atmosphere-feedback.md)

## Proof depends on

None.

## Sources

- J. Bjerknes, Atmospheric teleconnections from the equatorial Pacific, Mon. Wea. Rev. 97 (1969), 163–172, [DOI:10.1175/1520-0493(1969)097<0163:ATFTEP>2.3.CO;2](https://doi.org/10.1175/1520-0493%281969%29097%3C0163:ATFTEP%3E2.3.CO;2)
- K. E. Trenberth, Signal versus Noise in the Southern Oscillation, Mon. Wea. Rev. 112 (1984), 326–332, [DOI:10.1175/1520-0493(1984)112<0326:SVNITS>2.0.CO;2](https://doi.org/10.1175/1520-0493%281984%29112%3C0326:SVNITS%3E2.0.CO;2)
