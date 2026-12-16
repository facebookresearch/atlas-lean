# Saturation mixing ratio, specific humidity, and virtual temperature

The saturation mixing ratio and saturation specific humidity express the equilibrium mass of water vapor per unit mass of dry or moist air as explicit rational functions of total pressure and the Clausius–Clapeyron saturation vapor pressure.

Let $R_d > 0$ and $R_v > 0$ be the specific gas constants of dry air and water vapor with molecular-weight ratio $\varepsilon = R_d / R_v \in (0, 1)$, let $T > 0$ be absolute temperature, let $e \in [0, p)$ be the water-vapor partial pressure inside total moist-air pressure $p > 0$, and let $e_s(T) > 0$ denote the [strictly increasing saturation vapor pressure](../saturation-vapour-pressure/saturation-pressure-strict-mono.md).

Using the [ideal-gas density relation](../potential-temperature-and-poisson-s-relation/ideal-gas-density.md) $\rho_d = (p - e)/(R_d T)$ and $\rho_v = e/(R_v T)$ for dry air and vapor, the **water-vapor mixing ratio** $r = \rho_v/\rho_d$ and **specific humidity** $q = \rho_v/(\rho_d + \rho_v)$ are

$$
r = \frac{\varepsilon\,e}{p - e}, \qquad q = \frac{r}{1 + r} = \frac{\varepsilon\,e}{p - (1 - \varepsilon)e}.
$$

Whenever $p > e_s(T)$, setting $e = e_s(T)$ defines the **saturation mixing ratio** $r_s(T, p)$ and **saturation specific humidity** $q_s(T, p)$:

$$
r_s(T, p) = \frac{\varepsilon\,e_s(T)}{p - e_s(T)}, \qquad q_s(T, p) = \frac{\varepsilon\,e_s(T)}{p - (1 - \varepsilon)e_s(T)}.
$$

The **virtual temperature** $T_v = T\,\frac{1 + r/\varepsilon}{1 + r}$ is the temperature at which dry air at pressure $p$ has the same total density $\rho = \rho_d + \rho_v = p/(R_d T_v)$ as the moist air parcel.

## Depends on

- [Saturation vapour pressure strictly increases with temperature](../saturation-vapour-pressure/saturation-pressure-strict-mono.md)
- [Density from the ideal-gas law](../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Proof depends on

None.

## Sources

- K. A. Emanuel, *Atmospheric Convection*, Oxford University Press (1994), Section 4.1, [OUP](https://global.oup.com/academic/product/atmospheric-convection-9780195066302).
- C. F. Bohren and B. A. Albrecht, *Atmospheric Thermodynamics*, Oxford University Press (1998), Section 5.3, [OUP](https://global.oup.com/academic/product/atmospheric-thermodynamics-9780195099041).
- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 2.6, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
