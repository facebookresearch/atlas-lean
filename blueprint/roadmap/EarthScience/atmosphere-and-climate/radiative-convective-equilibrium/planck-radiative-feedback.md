# Planck radiative feedback parameter

The Planck radiative feedback parameter measures the direct restoring change in top-of-atmosphere outgoing longwave radiation per unit vertically uniform warming of the surface and troposphere with all other radiative constituents held fixed.

Let $N(T_s, x) = F_{\mathrm{SW}}(T_s, x) - \mathrm{OLR}(T_s, x)$ be the net downward top-of-atmosphere radiative flux as a differentiable function of global-mean surface temperature $T_s > 0$ and a vector $x$ of atmospheric and surface state variables (water vapor, lapse rate, surface albedo, and clouds), with $\mathrm{OLR}$ denoting outgoing longwave radiation. The **Planck feedback parameter** $\lambda_P$ at a reference climate $(T_s, x)$ is defined as the partial derivative at fixed state $x$:

$$
\lambda_P = -\left.\frac{\partial\,\mathrm{OLR}}{\partial T_s}\right|_{x}.
$$

For an idealized grey or blackbody emitter with outgoing flux $\mathrm{OLR}(T_e) = \sigma T_e^4$ from the [Lambertian blackbody flux law](../stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md) and $\partial T_e / \partial T_s = 1$ at $T_e > 0$ and $\sigma > 0$, this evaluates to

$$
\lambda_P = -4\sigma T_e^3 < 0.
$$

Given a radiative forcing $\Delta F$ and $\lambda_P < 0$, the **no-feedback (Planck) equilibrium temperature response** is $\Delta T_0 = -\Delta F / \lambda_P$. Sign convention: negative feedback parameters stabilize climate ($\Delta N < 0$ for $\Delta T_s > 0$), while positive feedback parameters amplify warming.

## Depends on

- [Hemispheric integration of Lambertian intensity gives σT⁴](../stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md)

## Proof depends on

None.

## Sources

- G. Roe, *Feedbacks, timescales, and seeing red*, Annu. Rev. Earth Planet. Sci. 37 (2009), 93–115, Section 2, [DOI:10.1146/annurev.earth.061008.134734](https://doi.org/10.1146/annurev.earth.061008.134734).
- B. J. Soden and I. M. Held, *An assessment of climate feedbacks in coupled ocean–atmosphere models*, J. Climate 19(14) (2006), 3354–3360, Section 2, [DOI:10.1175/JCLI3799.1](https://doi.org/10.1175/JCLI3799.1).
