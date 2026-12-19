# Atmospheric mixing ratio, column density, and Dobson unit

The volume mixing ratio $C_X = n_X/n_a$ of a trace gas $X$ is its number density divided by the number density of air, its column abundance $\Omega_X = \int_0^\infty n_X(z)\,dz$ is the vertically integrated number density, and one Dobson unit is about $2.687\times 10^{20}$ molecules per square meter of column.

Let $z \ge 0$ be height above the surface, let $n_a(z) > 0$ be the number density of air (all molecules, water vapor included, per unit volume), and let $n_X(z) \ge 0$ be the number density of a gas $X$ contained in that air, so that $n_X(z) \le n_a(z)$. For an ideal gas at pressure $p > 0$ and temperature $T > 0$, $n_a = p/(k_B T)$, where $k_B$ is the Boltzmann constant.

**Definition.** The *volume mixing ratio* of $X$ at height $z$ is

$$
C_X(z) = \frac{n_X(z)}{n_a(z)} \in [0, 1],
$$

a dimensionless number usually reported in parts per million by volume ($10^{-6}$, ppmv), per billion ($10^{-9}$, ppbv) or per trillion ($10^{-12}$, pptv). For an ideal-gas mixture, Dalton's law gives the equivalent form $C_X = p_X/p$, where $p_X$ is the partial pressure of $X$ and $p$ the total pressure. The *dry-air mixing ratio* is the variant $n_X/n_{\mathrm{dry}}$ with $n_{\mathrm{dry}} = n_a - n_{\mathrm{H_2O}} > 0$, equal to $p_X/p_{\mathrm{dry}}$ with $p_{\mathrm{dry}} = p - p_{\mathrm{H_2O}}$; the two ratios coincide when the parcel contains no water vapor (or when $n_X = 0$). The *vertical column abundance* of $X$ is

$$
\Omega_X = \int_0^\infty n_X(z)\,dz,
$$

in molecules per unit horizontal area, defined whenever this integral is finite. The *Dobson unit* (DU) measures a column by the thickness, in units of $10^{-5}\,\mathrm{m}$, that the pure gas would occupy if brought to the standard temperature $T_0 = 273.15\,\mathrm{K}$ and pressure $p_0 = 101325\,\mathrm{Pa}$:

$$
\Omega_X[\mathrm{DU}] = \frac{\Omega_X}{L_0 \cdot 10^{-5}\,\mathrm{m}}, \qquad L_0 = \frac{p_0}{k_B T_0} \approx 2.6868 \times 10^{25}\,\mathrm{m}^{-3},
$$

so $1\,\mathrm{DU} \approx 2.687 \times 10^{20}$ molecules per $\mathrm{m}^2$, and a total ozone column of $300\,\mathrm{DU}$ is a $3\,\mathrm{mm}$ layer of pure ozone at standard conditions.

**Invariance under compression and expansion.** Consider an air parcel that contains fixed numbers $N_X \ge 0$ and $N_a > 0$ of molecules and is compressed or expanded to any volume $V > 0$ at any temperature (for example by dry adiabatic ascent or descent, with no chemistry and no mixing across its boundary). Its number densities $n_X = N_X/V$ and $n_a = N_a/V$ both scale as $1/V$, so its mixing ratio $C_X = N_X/N_a$ does not depend on $V$ or $T$. The number density $n_X$ changes with $V$, while the partial pressure $p_X = N_Xk_BT/V$ depends on $T/V$; an isobaric cooling, for instance, shrinks the parcel and raises $n_X$ but leaves $p_X$ unchanged. This is why the mixing ratio, not the number density, is the conserved tracer variable of atmospheric transport.

**Context: column of a well-mixed gas.** In the [hydrostatic isothermal atmosphere](../../../atmosphere-and-climate/isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md) with scale height $H = k_B T/(m_a g) > 0$, where $m_a$ is the mean molecular mass of air and $g$ the gravitational acceleration, $n_a(z) = n_a(0)\,e^{-z/H}$; if $C_X$ does not vary with height, integrating gives the column $\Omega_X = C_X\, n_a(0)\, H$.

## Depends on

- [Parts per million by volume](../../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/ppm-by-volume.md)

## Proof depends on

None.

## Sources

- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Chapter 1; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 1.6
