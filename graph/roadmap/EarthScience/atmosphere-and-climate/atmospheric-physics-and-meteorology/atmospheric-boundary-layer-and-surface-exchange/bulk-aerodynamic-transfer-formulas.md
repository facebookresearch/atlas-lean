# Bulk aerodynamic transfer formulas for momentum, heat, and moisture

Bulk aerodynamic formulas define surface fluxes from one-level wind, temperature and humidity: stress $\tau_0 = \rho C_D U^2$, sensible heat $H = \rho c_p C_H U(\theta_s - \theta_a)$ and latent heat $\lambda E = \rho L_v C_E U(q_s - q_a)$; the neutral drag coefficient is $\kappa^2/\ln^2(z/z_0)$.

**Bulk formulas.** Let $U > 0$ be the mean wind speed at a reference height $z$ in the surface layer, $\rho > 0$ the air density, $c_p > 0$ and $L_v > 0$ the specific heat and latent heat, $\theta_a$ and $q_a$ the potential temperature and specific humidity at height $z$, and $\theta_s$ and $q_s$ their surface values (over water $q_s$ is the saturation specific humidity at the surface temperature). With dimensionless transfer coefficients $C_D, C_H, C_E > 0$, the surface fluxes (positive upward, stress as magnitude) are defined by

$$
\tau_0 = \rho C_D U^2, \qquad H = \rho c_p C_H U(\theta_s - \theta_a), \qquad \lambda E = \rho L_v C_E U(q_s - q_a).
$$

The aerodynamic resistance to heat transfer is $r_a = 1/(C_H U)$, so $H = \rho c_p(\theta_s - \theta_a)/r_a$.

**Neutral drag coefficient.** In neutral stratification, with zero displacement height and the [logarithmic wind profile](neutral-logarithmic-wind-profile-and-roughness-length.md) $U = (u_\ast/\kappa)\ln(z/z_0)$ for $z > z_0 > 0$, the stress $\tau_0 = \rho u_\ast^2$ gives

$$
C_{DN} = \frac{\kappa^2}{\bigl(\ln(z/z_0)\bigr)^2} .
$$

For $z = 10\ \mathrm{m}$, $z_0 = 10^{-4}\ \mathrm{m}$ and $\kappa = 0.40$ this is about $1.2 \times 10^{-3}$, typical of the open ocean.

**Stability dependence.** Under [Monin–Obukhov similarity](monin-obukhov-similarity-theory-and-obukhov-length.md), measure heights above a common displacement reference and let the momentum, heat and moisture roughness lengths satisfy $z > \max(z_0, z_{0h}, z_{0q}) > 0$, all positive. Assume $\phi_m$, $\phi_h$, $\phi_q$ are positive and integrable on their integration paths, with arguments in $[0, 1]$ wherever the stable empirical fit is used, and set

$$
D_m = \int_{z_0}^{z}\phi_m(z'L^{-1})\,\frac{dz'}{z'}, \qquad D_h = \int_{z_{0h}}^{z}\phi_h(z'L^{-1})\,\frac{dz'}{z'}, \qquad D_q = \int_{z_{0q}}^{z}\phi_q(z'L^{-1})\,\frac{dz'}{z'},
$$

all positive. With $\bar{u}(z_0) = 0$, $U = u_\ast D_m/\kappa$ and $C_D = \kappa^2/D_m^2$. With the Businger–Dyer forms, $\phi_m < 1$ for $\zeta < 0$ and $\phi_m > 1$ for $\zeta > 0$, so $D_m$ is smaller than the neutral value $\ln(z/z_0)$ in unstable conditions and larger in stable ones, giving $C_D > C_{DN}$ and $C_D < C_{DN}$ respectively. For heat, take the kinematic heat flux constant with height and the surface value $\theta_s$ attained at $z_{0h}$; the similarity law $\partial_z\bar{\theta} = \theta_\ast\phi_h/(\kappa z)$ integrates to $\theta_a - \theta_s = \theta_\ast D_h/\kappa$, and $\overline{w'\theta'}_0 = -u_\ast\theta_\ast$ gives $C_H = \kappa^2/(D_m D_h)$. Moisture gives $C_E = \kappa^2/(D_m D_q)$ in the same way, with constant moisture flux and $q_s$ attained at $z_{0q}$.

## Depends on

- [Neutral logarithmic wind profile and aerodynamic roughness length](neutral-logarithmic-wind-profile-and-roughness-length.md)
- [Monin–Obukhov similarity theory and the Obukhov length](monin-obukhov-similarity-theory-and-obukhov-length.md)

## Proof depends on

- [Neutral logarithmic wind profile and aerodynamic roughness length](neutral-logarithmic-wind-profile-and-roughness-length.md)
- [Monin–Obukhov similarity theory and the Obukhov length](monin-obukhov-similarity-theory-and-obukhov-length.md)

## Sources

- J. R. Garratt, The Atmospheric Boundary Layer, Cambridge University Press (1992), Section 3.3
- D. L. Hartmann, Global Physical Climatology, 2nd ed., Elsevier (2016), Sections 4.5–4.6, [DOI:10.1016/B978-0-12-328531-7.00004-9](https://doi.org/10.1016/B978-0-12-328531-7.00004-9)
