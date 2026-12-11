# Bjerknes positive ocean–atmosphere feedback in the equatorial Pacific

The Bjerknes feedback is the coupled equatorial Pacific instability mechanism in which eastern-Pacific surface warming weakens the easterly trade winds, flattening the zonal thermocline tilt and reducing cold upwelling, which further amplifies the eastern warming.

Let $T_E$ denote the eastern equatorial Pacific sea-surface temperature anomaly, let $\tau_x$ denote the basin-averaged equatorial zonal wind-stress anomaly (positive eastward, i.e., weakened trade winds), and let $h_E, h_W$ denote eastern and western equatorial thermocline depth anomalies adjusted on the fast [equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md) timescale. Under linear atmospheric Walker-circulation response, zonal Sverdrup/thermocline tilt balance, and linearized upper-ocean heat balance with thermal damping $\epsilon_T > 0$, the **linear Bjerknes feedback coupling** consists of the relations

$$
\tau_x = \mu_a T_E, \qquad h_E - h_W = \beta_h \tau_x, \qquad \frac{dT_E}{dt} = -\epsilon_T T_E + \gamma_T h_E + \gamma_u \tau_x,
$$

with coupling sensitivities $\mu_a > 0$, $\beta_h > 0$, $\gamma_T > 0$ (thermocline feedback on upwelling temperature via [Ekman divergence](../ekman-transport-and-ekman-pumping/ekman-pumping-divergence.md)), and $\gamma_u \ge 0$ (zonal-advection and Ekman-upwelling feedbacks). Eliminating $\tau_x$ and $h_E = h_W + \beta_h \mu_a T_E$ defines the **net Bjerknes growth-rate parameter**

$$
R = \mu_a(\gamma_T \beta_h + \gamma_u) - \epsilon_T.
$$

Positive coupling $\mu_a(\gamma_T \beta_h + \gamma_u) > 0$ counteracts thermal damping $-\epsilon_T$ and drives positive SST growth whenever $R > 0$ at fixed $h_W$.

## Depends on

- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)
- [Divergence of Ekman transport is the stress curl over ρ₀ f](../ekman-transport-and-ekman-pumping/ekman-pumping-divergence.md)

## Proof depends on

None.

## Sources

- J. Bjerknes, *Atmospheric teleconnections from the equatorial Pacific*, Mon. Weather Rev. 97(3) (1969), 163–172, [DOI:10.1175/1520-0493(1969)097<0163:ATFTEP>2.3.CO;2](https://doi.org/10.1175/1520-0493(1969)097<0163:ATFTEP>2.3.CO;2).
- F.-F. Jin, *An equatorial ocean recharge paradigm for ENSO. Part I: Conceptual model*, J. Atmos. Sci. 54(7) (1997), 811–829, Section 2, [DOI:10.1175/1520-0469(1997)054<0811:AEORPF>2.0.CO;2](https://doi.org/10.1175/1520-0469(1997)054<0811:AEORPF>2.0.CO;2).
