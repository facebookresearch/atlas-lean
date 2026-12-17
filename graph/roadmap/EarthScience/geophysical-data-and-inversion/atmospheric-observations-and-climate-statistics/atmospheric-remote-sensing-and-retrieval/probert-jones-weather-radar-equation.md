# Probert–Jones meteorological radar equation for distributed Rayleigh targets

In the narrow-beam, thin-shell model of a pulsed weather radar filled by Rayleigh-scattering drops, the ensemble-mean received power is $P_r = \pi^3 P_t G^2 \theta\phi\, c\tau_p |K|^2 Z / (1024 \ln 2\, \lambda^2 r^2)$: it falls as $r^{-2}$, not $r^{-4}$, because the sampled volume grows as $r^2$.

**Setting.** A monostatic pulsed radar with peak transmitted power $P_t > 0$, wavelength $\lambda > 0$, pulse duration $\tau_p > 0$ and the same antenna for transmission and reception, with linear (not decibel) on-axis gain $G > 0$. The one-way normalized power pattern is Gaussian, $f^2 = \exp\bigl(-4\ln 2\,(\alpha^2/\theta^2 + \beta^2/\phi^2)\bigr)$ in horizontal and vertical offsets $\alpha$, $\beta$ from the axis, with half-power full widths $\theta > 0$ and $\phi > 0$ in radians. The equation is exact within the following approximating model, and is the leading-order result for a physical radar:

- (narrow beam) solid angle is $d\Omega = d\alpha\,d\beta$ and the angular integrals extend over the whole $(\alpha, \beta)$ plane;
- (thin shell) the resolution volume at range $r > 0$ is a shell of radial depth $c\tau_p/2$ with a rectangular range weight, and $r^{-2}$ is treated as constant across it ($r \gg c\tau_p$, far field), with $c$ the speed of light;
- the beam is uniformly filled by randomly placed homogeneous nonmagnetic spheres whose radii $a = D/2$ satisfy both quasistatic Rayleigh conditions of the linked scattering result, $ka \ll 1$ and $|\sqrt{\epsilon}|\,ka \ll 1$ with $k = 2\pi/\lambda$ (the size outside and inside the drop), all with relative permittivity $\epsilon \ne -2$ and dielectric factor $K = (\epsilon - 1)/(\epsilon + 2)$;
- single scattering, no attenuation along the path and a matched receiver; the complex echo of drop $l$ is $A_l e^{\mathrm{i}\varphi_l}$, where, conditional on the drop configuration, the phases $\varphi_l$ are independent, uniformly distributed on $[0, 2\pi)$ and independent of the amplitudes $A_l$, so that $\mathbb{E}[A_l e^{\mathrm{i}\varphi_l}\,\overline{A_{l'} e^{\mathrm{i}\varphi_{l'}}}] = 0$ for $l \ne l'$ and the ensemble-mean echo power is the sum of the single-drop powers.

The radar reflectivity factor is $Z = \int_0^\infty N(D)\,D^6\,dD$, assumed finite, where $N(D)\,dD$ is the number of drops per unit volume with diameter in $[D, D + dD]$.

**Theorem.** In this model the ensemble-mean received power is

$$
\bar P_r = \frac{\pi^3 P_t\, G^2\, \theta\, \phi\, c\, \tau_p\, |K|^2}{1024\, \ln 2\; \lambda^2}\, \frac{Z}{r^2} .
$$

**Proof.** The backscattering cross section is $4\pi$ times the differential cross section at scattering angle $\pi$. From the [Rayleigh scattering result](../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/rayleigh-scattering-by-a-small-dielectric-sphere.md) with radius $a = D/2$ and wavenumber $k = 2\pi/\lambda$, $(d\sigma/d\Omega)_{\pi} = k^4 a^6 |K|^2$ (the dipole radiates fully in the backward direction, for either incident polarization), so

$$
\sigma_b = 4\pi\,k^4 a^6\,|K|^2 = \frac{\pi^5\,|K|^2\,D^6}{\lambda^4} ,
$$

which differs from the total scattering cross section $\tfrac{8\pi}{3}k^4 a^6 |K|^2$. A point target at offsets $(\alpha, \beta)$ returns $P_t G^2 \lambda^2 \sigma_b f^4/((4\pi)^3 r^4)$. Summing over drops in the shell (the cross terms of the total echo power have zero mean by the phase assumption), of volume $r^2 (c\tau_p/2)\,d\alpha\,d\beta$ per angular element, and using $\int\!\!\int f^4\,d\alpha\,d\beta = \pi\theta\phi/(8\ln 2)$ for the Gaussian pattern,

$$
\bar P_r = \frac{P_t G^2 \lambda^2}{(4\pi)^3 r^4} \cdot r^2 \cdot \frac{c\tau_p}{2} \cdot \frac{\pi\theta\phi}{8\ln 2} \cdot \frac{\pi^5 |K|^2 Z}{\lambda^4},
$$

which simplifies to the stated formula since $(4\pi)^3 \cdot 2 \cdot 8 = 1024\,\pi^3$.

**Conventions and limits.** In SI units $Z$ is in $\mathrm{m}^6\,\mathrm{m}^{-3}$; the customary unit $\mathrm{mm}^6\,\mathrm{m}^{-3}$ equals $10^{-18}\,\mathrm{m}^6\,\mathrm{m}^{-3}$, and for $Z > 0$, $\mathrm{dBZ} = 10\log_{10}(Z / 1\,\mathrm{mm}^6\,\mathrm{m}^{-3})$. Operational radars assume the value of $|K|^2$ for liquid water and report the equivalent reflectivity factor $Z_e$. Without the thin-shell approximation the radial integral of $s^{-2}$ across a shell of depth $h$ is $h/(r^2 - h^2/4)$ rather than $h/r^2$; ice, drops outside the Rayleigh regime, partial beam filling and attenuation also break the formula.

## Depends on

- [Rayleigh scattering cross section of a small dielectric sphere](../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/rayleigh-scattering-by-a-small-dielectric-sphere.md)

## Proof depends on

- [Rayleigh scattering cross section of a small dielectric sphere](../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/rayleigh-scattering-by-a-small-dielectric-sphere.md)

## Sources

- J. R. Probert-Jones, The radar equation in meteorology, Quart. J. Roy. Meteor. Soc. 88 (1962), 485–495, [DOI:10.1002/qj.49708837810](https://doi.org/10.1002/qj.49708837810)
- R. J. Doviak and D. S. Zrnić, Doppler Radar and Weather Observations, 2nd ed., Academic Press (1993), Chapter 4
