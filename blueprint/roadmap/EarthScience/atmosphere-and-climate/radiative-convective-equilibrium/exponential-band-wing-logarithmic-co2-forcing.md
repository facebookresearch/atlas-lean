# Logarithmic CO2 radiative forcing from exponential absorption band wings

For a greenhouse gas whose absorption band decays exponentially in wavenumber away from an optically thick band center, changing the gas concentration shifts the effective emission band edges logarithmically and produces a radiative forcing proportional to $\ln(C/C_0)$.

Let $\nu_0 > 0$, $\nu_w > 0$, $\kappa_0 > 0$, and $M > 0$ be the band-center wavenumber, exponential wing width, peak absorption cross section, and atmospheric column mass, and model the smoothed band absorption coefficient by

$$
\kappa(\nu) = \kappa_0 \exp\!\left(-\frac{|\nu - \nu_0|}{\nu_w}\right).
$$

For gas concentration $C > 0$, the column [optical depth](../optical-depth-and-transmission/optical-depth.md) at wavenumber $\nu$ is $\tau(\nu, C) = C M \kappa(\nu)$. Assume the band center is optically thick at both $C_0 > 0$ and $C > 0$, meaning $C_0 M \kappa_0 > 1$ and $C M \kappa_0 > 1$. Define the unit-optical-depth band half-width $\Delta\nu(C) > 0$ by $\tau(\nu_0 \pm \Delta\nu(C), C) = 1$, and approximate the outgoing spectral flux by the two-level step model: $\pi B(\nu_0, T_{\mathrm{trop}})$ for $|\nu - \nu_0| \le \Delta\nu(C)$ (optically thick band emitting from the cold tropopause $T_{\mathrm{trop}}$) and $\pi B(\nu_0, T_s)$ for $|\nu - \nu_0| > \Delta\nu(C)$ (optically thin window emitting from the warmer surface $T_s > T_{\mathrm{trop}}$), with constant spectral flux contrast $\Delta F_B = \pi(B(\nu_0, T_s) - B(\nu_0, T_{\mathrm{trop}})) > 0$ across the shifted wings.

**Band-edge shift.** Solving $C M \kappa_0 \exp(-\Delta\nu(C)/\nu_w) = 1$ gives $\Delta\nu(C) = \nu_w \ln(C M \kappa_0)$, so each wing shifts outward by $\Delta\nu(C) - \Delta\nu(C_0) = \nu_w \ln(C/C_0)$.

**Logarithmic radiative forcing.** Integrating the spectral flux difference across both shifted wings yields the top-of-atmosphere radiative forcing (reduction in outgoing longwave flux from $C_0$ to $C$ at fixed temperatures):

$$
\Delta F(C_0 \to C) = 2\nu_w \Delta F_B \ln\!\left(\frac{C}{C_0}\right).
$$

In particular, every concentration doubling $C = 2C_0$ in the optically thick regime produces the same constant forcing $\Delta F_{2\times} = 2\nu_w \Delta F_B \ln 2$, independent of the baseline concentration $C_0$.

## Expansion

Statement prerequisites:

- [Optical depth of an absorbing layer](../optical-depth-and-transmission/optical-depth.md)
- [Explicit solution of the nonscattering transfer equation](../radiative-transfer-without-scattering/explicit-form.md)

Proof prerequisites:

- [Optical depth of an absorbing layer](../optical-depth-and-transmission/optical-depth.md)
- [Explicit solution of the nonscattering transfer equation](../radiative-transfer-without-scattering/explicit-form.md)

## Sources

- D. J. Wilson and J. Gea-Banacloche, *Simple model to estimate the contribution of atmospheric CO2 to the Earth's greenhouse effect*, Am. J. Phys. 80(4) (2012), 306–315, Section III, [DOI:10.1119/1.3681188](https://doi.org/10.1119/1.3681188).
- D. M. Romps, J. T. Seeley, and J. P. Edman, *Why the forcing from carbon dioxide scales as the logarithm of its concentration*, J. Climate 35(13) (2022), 4027–4047, Section 2, [DOI:10.1175/JCLI-D-21-0275.1](https://doi.org/10.1175/JCLI-D-21-0275.1).
- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 4.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
