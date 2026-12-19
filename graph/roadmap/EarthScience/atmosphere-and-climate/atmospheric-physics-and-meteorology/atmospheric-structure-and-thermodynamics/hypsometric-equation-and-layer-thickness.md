# Hypsometric equation and atmospheric layer thickness

**Theorem.** In a hydrostatic column of moist ideal gas, the geopotential-height thickness between isobaric surfaces $p_1 > p_2 > 0$ is $(R_d \bar{T}_v/g_0)\ln(p_1/p_2)$, where $\bar{T}_v$ is the $d\ln p$-weighted mean virtual temperature of the layer; at fixed endpoint pressures a warmer layer is thicker.

Let $R_d > 0$ be the specific gas constant of dry air and $g_0 > 0$ a fixed reference gravity. On a height interval $[z_1, z_2]$ with $z_1 < z_2$, let gravity $g(z) > 0$ be continuous and define the geopotential $\Phi$ by $d\Phi/dz = g(z)$ and the geopotential height $Z = \Phi/g_0$, a length. Let the pressure $p : [z_1, z_2] \to (0, \infty)$ be continuously differentiable and the [virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md) $T_v : [z_1, z_2] \to (0, \infty)$ be continuous. Assume, as hypotheses, hydrostatic balance $dp/dz = -\rho g$ and the moist ideal-gas law $p = \rho R_d T_v$, so $\rho = p/(R_d T_v) > 0$.

Under these hypotheses $dp/dz = -g p/(R_d T_v) < 0$, so $p$ is strictly decreasing and $p_1 = p(z_1) > p_2 = p(z_2)$. Writing $T_v$ as a continuous function of $p \in [p_2, p_1]$ and setting

$$
\bar{T}_v = \frac{1}{\ln(p_1/p_2)} \int_{p_2}^{p_1} T_v(p)\,\frac{dp}{p},
$$

the geopotential-height thickness of the layer is

$$
Z_2 - Z_1 = \frac{R_d}{g_0} \int_{p_2}^{p_1} T_v(p)\,\frac{dp}{p} = \frac{R_d \bar{T}_v}{g_0} \ln\frac{p_1}{p_2} > 0,
$$

with $\min T_v \le \bar{T}_v \le \max T_v$ over the layer. For fixed $p_1 > p_2$ the thickness is strictly increasing in $\bar{T}_v$.

**Proof.** The two hypotheses give $d\Phi = g\,dz = -dp/\rho = -R_d T_v\,d\ln p$. Integrate from $z_1$ to $z_2$ and change variables to $p$, which is legitimate because $p$ is strictly decreasing and $C^1$; the mean-value bounds hold because $dp/p$ is a positive measure on $[p_2, p_1]$ of total mass $\ln(p_1/p_2)$.

As a corollary, for constant $T_v$ and $g = g_0$ the formula inverts to $p_2 = p_1 \exp(-g_0 (Z_2 - Z_1)/(R_d T_v))$, the [isothermal scale-height profile](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md) with scale height $H = R_d T_v/g_0$. Using $T_v$ rather than $T$ absorbs the lower density of water vapor into the dry-air gas constant.

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)
- [Hydrostatic isothermal atmosphere and its scale height](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)

## Proof depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)

## Sources

- J. M. Wallace and P. V. Hobbs, Atmospheric Science: An Introductory Survey, 2nd ed., Academic Press (2006), Section 3.2.2, [DOI:10.1016/C2009-0-00034-8](https://doi.org/10.1016/C2009-0-00034-8)
- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 1.4.2, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
