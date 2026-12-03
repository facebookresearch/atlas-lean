# Standard crop evapotranspiration

A reference evapotranspiration rate measures atmospheric demand on one standardized grass surface. A particular crop uses water differently. FAO-56 handles this by scaling the reference rate with a dimensionless crop coefficient that bundles the crop's differences from the reference surface.

Fix one field and one time step, with constant representative $K_c$ and reference ET rate on that step. Let $\mathrm{ET}_o$ be a supplied real [reference evapotranspiration](reference-evapotranspiration.md) rate for that field and period, in mm/day, with $\mathrm{ET}_o \ge 0$. Let $K_c$ be a crop coefficient for the same crop, field and period, dimensionless, with $K_c \ge 0$. The **standard crop evapotranspiration** is the function $\mathrm{ET}_c : [0,\infty) \times [0,\infty) \to [0,\infty)$ given by

$$
\mathrm{ET}_c(\mathrm{ET}_o, K_c) = K_c \, \mathrm{ET}_o ,
$$

with value in mm/day, read as a depth of water per unit field area per day. The assumptions are:

- $\mathrm{ET}_o$ and $K_c$ refer to the same field and the same period; the definition does not combine values taken from different periods or locations.
- The nonnegativity restrictions $\mathrm{ET}_o \ge 0$ and $K_c \ge 0$ are part of the domain. The boundary cases are included: if $\mathrm{ET}_o = 0$ or $K_c = 0$, then $\mathrm{ET}_c = 0$.
- "Standard" means the crop is disease-free and well fertilized, grows in a large field under optimal soil water conditions, and reaches full production under the given climate. The coefficient $K_c$ must be one intended for those conditions.
- No division occurs, so no denominator has to be nonzero.

## Interpretation

The factor $K_c$ collects the ways a crop differs from the reference grass: crop height, albedo, canopy resistance, and evaporation from the soil. Most weather effects enter through $\mathrm{ET}_o$; $K_c$ also varies with climate to a limited extent. When $K_c > 1$, the crop uses more water than the reference surface under the same weather. When $K_c < 1$, it uses less. The output is a potential rate under standard conditions. It is not the actual rate of a crop under water stress or poor management.

## Caveats

- FAO-56 Table 12 lists single crop coefficients for non-stressed, well-managed crops in a subhumid climate (minimum relative humidity about 45%, wind speed at 2 m about 2 m/s). Using those tabulated values elsewhere requires FAO-56's climatic adjustment. That adjustment changes the input $K_c$; it does not change this definition.
- This definition takes one lumped coefficient. Splitting the coefficient into a basal part and a soil-evaporation part, and reducing it for water stress, is a different function, treated on the [dual-coefficient adjusted evapotranspiration page](dual-coefficient-adjusted-evapotranspiration.md) and not restated here.
- The definition does not say how to compute $\mathrm{ET}_o$ from weather data.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration: Guidelines for Computing Crop Water Requirements*, FAO Irrigation and Drainage Paper 56, 1998, [Chapter 5, “Crop coefficient approach”](https://www.fao.org/4/x0490e/x0490e0a.htm): the four crop characteristics integrated in $K_c$.
- R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration: Guidelines for Computing Crop Water Requirements*, FAO Irrigation and Drainage Paper 56, 1998, [Chapter 6, eq. 58 and Table 12](https://www.fao.org/4/x0490e/x0490e0b.htm).
- R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration: Guidelines for Computing Crop Water Requirements*, FAO Irrigation and Drainage Paper 56, 1998, [Chapter 1, ET concepts (crop evapotranspiration under standard conditions)](https://www.fao.org/4/x0490e/x0490e04.htm).
