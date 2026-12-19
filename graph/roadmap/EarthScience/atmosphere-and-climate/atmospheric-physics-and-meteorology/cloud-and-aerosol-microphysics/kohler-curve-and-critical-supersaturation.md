# Köhler curve and critical supersaturation for cloud-droplet activation

**Theorem.** Combining the Kelvin and Raoult effects to first order gives the truncated Köhler function $s(r) = a/r - b/r^3$ for the equilibrium supersaturation over a solution droplet; it has a unique maximum at $r_\ast = \sqrt{3b/a}$ with critical supersaturation $s_\ast = \sqrt{4a^3/(27b)}$.

Let $a = 2\sigma/(\rho_w R_v T) > 0$ be the [Kelvin](kelvin-curvature-equation-for-spherical-droplets.md) coefficient and $b > 0$ the [Raoult](raoult-solute-vapor-pressure-lowering.md) solute coefficient. The equilibrium saturation ratio over a solution droplet of radius $r$ in this model is $S(r) = e^{a/r}/(1 + b/r^3)$; for $a/r \ll 1$ and $b/r^3 \ll 1$ its first-order expansion is the truncated Köhler function

$$
s(r) = \frac{a}{r} - \frac{b}{r^3} \approx S(r) - 1, \qquad r > 0 .
$$

**Statement.** For the truncated function on $(0, \infty)$:

- $s(r) < 0$ for $r < \sqrt{b/a}$, $s = 0$ at $r = \sqrt{b/a}$, and $s(r) > 0$ beyond;
- $s'(r) = (3b - a r^2)/r^4$, so $s$ is strictly increasing on $(0, r_\ast]$ and strictly decreasing on $[r_\ast, \infty)$ with $r_\ast = \sqrt{3b/a}$;
- the global maximum is $s_\ast = s(r_\ast) = 2a/(3r_\ast) = \sqrt{4a^3/(27b)}$;
- $s(r) \to 0^{+}$ as $r \to \infty$ and $s(r) \to -\infty$ as $r \to 0^{+}$.

**Equilibria.** For an ambient supersaturation $s_{\mathrm{env}}$: if $0 < s_{\mathrm{env}} < s_\ast$, the equation $s(r) = s_{\mathrm{env}}$ has exactly two roots $r_1 < r_\ast < r_2$; if $s_{\mathrm{env}} = s_\ast$, exactly one, the tangent root $r_\ast$; if $s_{\mathrm{env}} > s_\ast$, none. Under growth kinetics $r\,dr/dt = G\,(s_{\mathrm{env}} - s(r))$ with $G > 0$ and $s_{\mathrm{env}}$ held fixed, $r_1$ is stable (haze), $r_2$ is unstable, and for $s_{\mathrm{env}} > s_\ast$ the right side stays positive and bounded below by $G(s_{\mathrm{env}} - s_\ast) > 0$, so $r^2$ grows at least linearly in time: the droplet is activated. Since $s_\ast \propto b^{-1/2}$, particles with more soluble material activate at lower supersaturation.

**Proof.** The sign of $s'$ is that of $3b - a r^2$, and $s(r_\ast) = (a - b/r_\ast^2)/r_\ast = (2a/3)/r_\ast$. The root counts follow from strict monotonicity on each side of $r_\ast$ and the two limits; stability follows from the sign of $s_{\mathrm{env}} - s(r)$ on each side of each root.

These global statements hold for the truncated function only. The unexpanded expression has stationarity condition $a(r^3 + b) = 3br$, close to the truncated one when $b/r^3$ is small.

## Depends on

- [Kelvin curvature equation for spherical water droplets](kelvin-curvature-equation-for-spherical-droplets.md)
- [Raoult solute vapor-pressure lowering in aqueous aerosol droplets](raoult-solute-vapor-pressure-lowering.md)

## Proof depends on

- [Kelvin curvature equation for spherical water droplets](kelvin-curvature-equation-for-spherical-droplets.md)
- [Raoult solute vapor-pressure lowering in aqueous aerosol droplets](raoult-solute-vapor-pressure-lowering.md)

## Sources

- H. Köhler, The nucleus in and the growth of hygroscopic droplets, Trans. Faraday Soc. 32 (1936), 1152–1161, [DOI:10.1039/TF9363201152](https://doi.org/10.1039/TF9363201152)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 17.1–17.2
