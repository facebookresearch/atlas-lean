# Raoult solute vapor-pressure lowering in aqueous aerosol droplets

Raoult's law is adopted as the ideal-solution constitutive law $e_{\mathrm{sol}}/e_s = n_w/(n_w + i n_s)$, the effective mole fraction of water; for a dilute spherical droplet of radius $r$ this ratio is written $1/(1 + b/r^3)$ and approximated by $1 - b/r^3$.

Let $T > 0$ and let $e_s(T) > 0$ be the [saturation vapor pressure](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md) over flat pure water. Consider a flat solution containing $n_w > 0$ moles of water and $n_s \ge 0$ moles of solute, each formula unit yielding $i \ge 1$ effective solute particles (the van 't Hoff factor: $i = 1$ for a nonelectrolyte, an effective value for real electrolytes).

**Ideal-solution vapor pressure.** The equilibrium vapor pressure over the solution is defined, in the ideal-solution model, by

$$
\frac{e_{\mathrm{sol}}}{e_s(T)} = \frac{n_w}{n_w + i\,n_s} = \frac{1}{1 + i n_s/n_w} \in (0, 1],
$$

equal to $1$ exactly when $n_s = 0$. Real aqueous solutions deviate from this law, increasingly so at high concentration.

**Dilute spherical droplet.** For a droplet of radius $r > 0$ containing a dissolved solute mass $M_s > 0$ of molar mass $m_s > 0$, write $n_s = M_s/m_s$ and, neglecting the solute's volume, $n_w = \tfrac43\pi r^3\rho_w/m_w$ with water density $\rho_w > 0$ and molar mass $m_w > 0$. This gives $i n_s/n_w = b/r^3$ with

$$
b = \frac{3\,i\,M_s\,m_w}{4\pi\rho_w m_s} > 0,
$$

and the solute effect is $e_{\mathrm{sol}}/e_s = 1/(1 + b/r^3)$. Writing $\xi = b/r^3$, the identity $1/(1 + \xi) = 1 - \xi + \xi^2/(1 + \xi)$ gives

$$
0 \le \frac{1}{1 + \xi} - (1 - \xi) \le \xi^2,
$$

so the dilute form $1 - b/r^3$ has error at most $(b/r^3)^2$ within the zero-solute-volume model. The solute term matters most for small droplets and vanishes as $r \to \infty$; the extrapolation toward the dry particle is not a physical law for concentrated solutions.

## Depends on

- [Saturation vapour pressure strictly increases with temperature](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md)

## Proof depends on

None.

## Sources

- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 6
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 17.2
- H. R. Pruppacher and J. D. Klett, Microphysics of Clouds and Precipitation, 2nd ed., Springer (2010), Sections 4.5–4.6 and 6.5, [DOI:10.1007/978-0-306-48100-0](https://doi.org/10.1007/978-0-306-48100-0)
