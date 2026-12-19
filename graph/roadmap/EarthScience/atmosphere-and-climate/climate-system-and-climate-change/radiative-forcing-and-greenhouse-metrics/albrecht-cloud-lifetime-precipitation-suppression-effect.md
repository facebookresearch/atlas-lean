# Albrecht cloud-lifetime and drizzle-suppression indirect aerosol effect

The Albrecht (second indirect) aerosol effect is defined as the change in cloud water, cloud cover and lifetime caused by aerosol-induced suppression of drizzle: more droplets at fixed water mean smaller droplets and slower warm-rain formation; warm rain itself is commonly modelled by Kessler's threshold autoconversion closure.

**Definition (the effect).** Let a warm cloud have liquid water path $W \ge 0$ and droplet number concentration $N_d > 0$, set by the available cloud condensation nuclei. The Albrecht effect is the response of $W$, cloud fraction and cloud lifetime to a change in $N_d$ that acts through the precipitation (drizzle) rate. Its physical premise is that, at fixed liquid water content $\ell$ and liquid water density $\rho_w > 0$, the mean volume radius $r_v = \bigl(3\ell/(4\pi\rho_w N_d)\bigr)^{1/3}$ decreases as $N_d$ increases, and smaller droplets coalesce into drizzle less efficiently. Albrecht proposed, for marine stratocumulus, that the resulting drizzle suppression increases cloud water and fractional cloudiness; that sign is a hypothesis about the real atmosphere, not part of the definition. In the [effective radiative forcing](radiative-forcing-instantaneous-adjusted-and-effective.md) framework the effect is a rapid adjustment, while the brightening at fixed $W$ is the [Twomey effect](twomey-first-indirect-cloud-albedo-effect.md).

**Definition (Kessler autoconversion closure).** In Kessler's bulk parameterization, cloud water of content $\ell \ge 0$ (mass per unit volume) converts to rain at the rate

$$
P_{\mathrm{auto}}(\ell) = k\,\bigl(\ell - \ell_0\bigr)_+ , \qquad (y)_+ = \max(y, 0),
$$

with a prescribed rate constant $k > 0$ and a prescribed threshold content $\ell_0 \ge 0$, both independent of $N_d$. In this closure, conversion stops below the threshold and grows linearly above it.

Relation between the two: because the Kessler closure contains no droplet number, it cannot by itself represent the Albrecht effect; representing the effect requires an autoconversion closure in which the rate or the threshold depends on $N_d$ (or on droplet size), a separate modelling choice not defined on this page. With any such closure, holding $W$ fixed isolates drizzle suppression, while the steady water path depends on how the cloud-water source and sinks respond; observed and simulated water-path responses can have either sign, because smaller droplets also evaporate faster and enhance entrainment drying.

## Depends on

- [Twomey first indirect cloud-albedo susceptibility](twomey-first-indirect-cloud-albedo-effect.md)
- [Instantaneous, stratospheric-adjusted, and effective radiative forcing](radiative-forcing-instantaneous-adjusted-and-effective.md)

## Proof depends on

None.

## Sources

- B. A. Albrecht, Aerosols, Cloud Microphysics, and Fractional Cloudiness, Science 245 (1989), 1227–1230, [DOI:10.1126/science.245.4923.1227](https://doi.org/10.1126/science.245.4923.1227)
- E. Kessler, On the Distribution and Continuity of Water Substance in Atmospheric Circulations, Meteor. Monogr. 10 (No. 32), American Meteorological Society (1969), 1–84, [DOI:10.1007/978-1-935704-36-2_1](https://doi.org/10.1007/978-1-935704-36-2_1)
