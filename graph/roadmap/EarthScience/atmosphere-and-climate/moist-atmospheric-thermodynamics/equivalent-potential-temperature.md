# Equivalent potential temperature of moist air

The equivalent potential temperature $\theta_e$ is the dry-air potential temperature a moist parcel attains after condensing all of its water vapor adiabatically and returning dry-adiabatically to a reference pressure $p_{\mathrm{ref}}$.

Let $p_{\mathrm{ref}} > 0$, $p > 0$, $T > 0$, $0 < R_d < c_p$, and $L_v > 0$, let $\theta = T (p_{\mathrm{ref}}/p)^{R_d/c_p}$ be the dry [potential temperature](../potential-temperature-and-poisson-s-relation/potential-temperature-const-of-poisson.md), and let $r \ge 0$ be the [water-vapor mixing ratio](saturation-mixing-ratio-and-specific-humidity.md).

In the standard **pseudo-adiabatic approximation** (neglecting condensed-water heat capacity and taking constant latent heat $L_v$), the **equivalent potential temperature** of a saturated parcel with $r = r_s(T, p)$ is

$$
\theta_e = \theta\,\exp\!\left(\frac{L_v\,r_s}{c_p\,T}\right).
$$

More generally, for a reversible moist-air parcel with total water mixing ratio $r_t = r + r_l$, liquid-water and vapor isobaric specific heats $c_l, c_{pv} > 0$, Kirchhoff temperature-dependent latent heat $L_v(T) = L_{v0} + (c_{pv} - c_l)(T - T_0)$ ($T_0, L_{v0} > 0$), dry-air partial pressure $p_d = p - e > 0$, relative humidity $\mathcal{H} = e/e_s(T) \in (0, 1]$, and effective heat capacity $c_m = c_p + r_t c_l$, the **reversible equivalent potential temperature** derived from moist-entropy conservation is

$$
\theta_{e,\mathrm{rev}} = T\left(\frac{p_{\mathrm{ref}}}{p_d}\right)^{R_d / c_m} \mathcal{H}^{-r R_v / c_m}\,\exp\!\left(\frac{L_v(T)\,r}{c_m\,T}\right),
$$

which reduces to $\theta_e$ when $r_t \ll 1$, $\mathcal{H} = 1$, $p_d \approx p$, and $L_v(T) \approx L_v$.

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)
- [Potential temperature is conserved along a Poisson adiabat](../potential-temperature-and-poisson-s-relation/potential-temperature-const-of-poisson.md)

## Proof depends on

None.

## Sources

- K. A. Emanuel, *Atmospheric Convection*, Oxford University Press (1994), Section 4.5, [OUP](https://global.oup.com/academic/product/atmospheric-convection-9780195066302).
- C. F. Bohren and B. A. Albrecht, *Atmospheric Thermodynamics*, Oxford University Press (1998), Section 6.7, [OUP](https://global.oup.com/academic/product/atmospheric-thermodynamics-9780195099041).
- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013), Section 9.5, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8).
