# Margules equilibrium frontal slope formula

Across a stationary sloping frontal surface separating two homogeneous air masses in hydrostatic and geostrophic balance, continuity of pressure fixes the slope: $\tan\alpha = (f/g)(\rho_wu_w - \rho_cu_c)/(\rho_c - \rho_w)$, where subscripts $w$ and $c$ denote the warm and cold air.

Use Cartesian coordinates with $x$ eastward, $y$ northward and $z$ upward, constant $f \ne 0$ and $g > 0$. Suppose all fields are independent of $x$ and $t$, and a frontal surface $z = h(y)$ separates cold air of constant density $\rho_c$ below it from warm air of constant density $\rho_w$ above it, with $\rho_c > \rho_w > 0$. In each air mass the zonal wind $u_i$ ($i = c, w$) is constant and the pressure $p_i$ satisfies hydrostatic and geostrophic balance,

$$
\frac{\partial p_i}{\partial z} = -\rho_ig, \qquad fu_i = -\frac{1}{\rho_i}\frac{\partial p_i}{\partial y},
$$

and pressure is continuous across the surface, $p_c(y, h(y)) = p_w(y, h(y))$. Then $h$ is affine and its slope is

$$
\tan\alpha = \frac{dh}{dy} = \frac{f}{g}\,\frac{\rho_wu_w - \rho_cu_c}{\rho_c - \rho_w}.
$$

The sign of the slope is set by the density-weighted momentum difference $\rho_wu_w - \rho_cu_c$, not by the shear alone: equal winds $u_w = u_c \ne 0$ still give a nonzero slope. If at an interface point both air masses obey the ideal gas law at the common pressure, so that $\rho_w/\rho_c = T_c/T_w$, then with $\bar T = (T_w + T_c)/2$ and $\Delta T = T_w - T_c > 0$ the exact slope there is

$$
\tan\alpha = \frac{f}{g}\left[\frac{\bar T\,(u_w - u_c)}{\Delta T} - \frac{u_w + u_c}{2}\right].
$$

When $\lvert u_w + u_c\rvert\,\Delta T \ll 2\bar T\,\lvert u_w - u_c\rvert$, the mean-wind term may be dropped, giving the familiar approximation $\tan\alpha \approx (f\bar T/(g\,\Delta T))(u_w - u_c)$, in which a cold-air wedge rising poleward ($\tan\alpha > 0$ for $f > 0$) goes with cyclonic shear $u_w > u_c$.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)

## Expansion

Integration gives $p_i = C_i - \rho_igz - \rho_ifu_iy$ with constants $C_i$. Continuity at $z = h(y)$ gives $(\rho_c - \rho_w)gh(y) = (C_c - C_w) - (\rho_cu_c - \rho_wu_w)fy$, and dividing by $(\rho_c - \rho_w)g > 0$ yields the slope. Substituting $\rho_w = \rho_cT_c/T_w$ and dividing numerator and denominator by $\rho_c/T_w$ gives $(u_wT_c - u_cT_w)/\Delta T$, which equals the bracket.

## Sources

- M. Margules, Über Temperaturschichtung in stationär bewegter und in ruhender Luft, Meteorol. Z. Hann-Band (1906), 243–254
- R. Steinacker and S. Brönnimann, Stationary flow near fronts, Meteorol. Z. 25(6) (2016), 805–809, [DOI:10.1127/metz/2016/0832](https://doi.org/10.1127/metz/2016/0832)
- B. Cushman-Roisin and J.-M. Beckers, Introduction to Geophysical Fluid Dynamics, 2nd ed., Academic Press (2011), Chapter 15, [DOI:10.1016/B978-0-12-088759-0.00015-8](https://doi.org/10.1016/B978-0-12-088759-0.00015-8) (background: constant-reference-density approximation)
