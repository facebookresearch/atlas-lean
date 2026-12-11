# Readily available root-zone water

The readily available water is the share of total available water that the FAO model permits a crop to extract before soil-water stress begins. Its threshold depends on a selected depletion fraction, not on conservation alone.

Fix a field of fixed area and a fixed root zone. Let $\mathrm{TAW}$ be the total available root-zone water in mm, with

$$
\mathrm{TAW} \ge 0 .
$$

Let $p$ be a dimensionless depletion fraction with

$$
0 \le p < 1 .
$$

The **readily available root-zone water** is

$$
\mathrm{RAW}(\mathrm{TAW}, p) = p \, \mathrm{TAW},
$$

measured in mm of water depth over the fixed field area, the same units as $\mathrm{TAW}$. No denominator appears, so no non-vanishing condition is needed. The endpoint cases are included. If $\mathrm{TAW} = 0$ or $p = 0$, then $\mathrm{RAW} = 0$. Because $p < 1$, the definition always gives $0 \le \mathrm{RAW} \le \mathrm{TAW}$, and $\mathrm{RAW} < \mathrm{TAW}$ whenever $\mathrm{TAW} > 0$.

## Interpretation

The fraction $p$ is the average share of $\mathrm{TAW}$ that the crop can extract from the root zone before it experiences water stress. Within the FAO soil-water-stress model, depletion at or below $\mathrm{RAW}$ receives no transpiration reduction; the stress-coefficient definition supplies the response above that threshold. Other stress mechanisms are not excluded by this threshold.

FAO-56 Table 22 gives typical values of $p$ for crop evapotranspiration around 5 mm/day and discusses adjustments for other crop-ET levels. Those are rules for selecting $p$, not consequences of this definition or the water balance; here $p$ is a supplied value in $[0,1)$.

The strict upper bound $p < 1$ matches the stress coefficient, which divides by $(1 - p)\,\mathrm{TAW}$. The bound is a domain restriction of this page, so pages that use $\mathrm{RAW}$ can rely on it.

## Depends on

- [Total available root-zone water](total-available-root-zone-water.md)

## Proof depends on

None.

## Sources

- Allen, Pereira, Raes and Smith, *Crop Evapotranspiration: Guidelines for Computing Crop Water Requirements*, FAO Irrigation and Drainage Paper 56, 1998, [Chapter 8, eq. 83 and Table 22](https://www.fao.org/4/x0490e/x0490e0e.htm).
