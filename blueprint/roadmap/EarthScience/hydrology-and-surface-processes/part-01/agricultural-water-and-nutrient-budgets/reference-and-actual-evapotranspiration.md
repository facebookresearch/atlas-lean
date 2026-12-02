# Reference, standard-crop and water-stress-adjusted evapotranspiration

Reference evapotranspiration describes demand from a standardized reference surface, not an actual crop's water loss. Crop and stress coefficients specify additional models that translate reference demand into standard-crop or water-stress-adjusted evapotranspiration.

## Setting and reference conditions

Fix one field area $A>0$ in m². Rates are water depths per time over that area, here mm/day. On a time step of length $\Delta t_i>0$ days, use constant representative model coefficients and rates; a rate times $\Delta t_i$ is an amount in mm. For continuously varying inputs, integrate the modeled rate instead.

FAO-56 Chapter 2, “Reference surface”, defines **reference evapotranspiration** $ET_o\ge0$ using a hypothetical grass reference surface: height 0.12 m, surface resistance 70 s/m, albedo 0.23, extensive, actively growing and well watered. It is standardized climatic demand. This page treats it as an input, not as a measurement of actual ET at the field.

**Standard-crop evapotranspiration** $ET_c$ refers to a disease-free, well-fertilized crop on a large field with optimal soil water under the given climate. The single crop coefficient formulation, Chapter 6 equation (58), is

$$
ET_c=K_cET_o,\qquad K_c\ge0.
$$

$K_c$ is dimensionless. The reference surface is fixed; the crop coefficient varies with crop, growth stage, climate and wetting conditions. Chapter 6 Table 12 gives typical coefficients for non-stressed, well-managed crops in a sub-humid climate and describes adjustments, not universal constants.

## Soil-water stress adjustment

Use the [root-zone water and depletion definitions](root-zone-water-content-and-storage.md), including $\mathrm{TAW}>0$, $0\le p<1$ and $0\le D_r\le\mathrm{TAW}$. They define $K_s\in[0,1]$ with a positive denominator $(1-p)\mathrm{TAW}$. This page models soil-water stress only; other non-standard growing conditions require further modeling.

For nonnegative basal crop coefficient $K_{cb}$ and soil-evaporation coefficient $K_e$, Chapter 8 equation (80) gives the **dual-coefficient form**:

$$
ET_{c,\mathrm{adj}}=(K_sK_{cb}+K_e)ET_o.
$$

Here $K_s$ scales the modeled transpiration part $K_{cb}ET_o$, not the soil-evaporation part $K_eET_o$. Chapter 8 calls this distinction generally more valid than scaling all ET.

Equation (81) gives the **single-coefficient approximation**:

$$
ET_{c,\mathrm{adj}}=K_sK_cET_o.
$$

FAO says this gives reasonable results where soil evaporation is a small part of crop ET. It is not an identity equating the two formulations for arbitrary coefficient choices.

The adjusted quantity is the model's estimate of **actual crop ET**, also denoted $ET_a$ in a water ledger. Actual ET can instead be supplied by observation or another justified estimator. Equating an observation with the model prediction is an additional modeling claim. Neither $ET_o$ nor unstressed $ET_c$ may simply replace a supplied actual-ET loss in a water budget.

## Time-aligned amounts

For the stepwise-constant dual model, the total over the chosen interval is

$$
E_a=\sum_{i=1}^{n}(K_{s,i}K_{cb,i}+K_{e,i})ET_{o,i}\Delta t_i.
$$

It is in mm; each indexed factor refers to the same step and field. In general, multiplying separate interval averages of coefficients and reference ET does not reproduce the sum of their products. With varying continuous inputs, use the integral of the pointwise product. The standard-condition total $E_c$ and actual total $E_a$ used for a yield comparison must cover the same period.

Tabulated or adjusted crop coefficients, the selected depletion fraction and the stress-response shape supply empirical/model information beyond water conservation. The balance accounts for actual water loss; it does not determine those model inputs. Estimating crop-response parameters is a graduate signpost.

## Depends on

- [Root-zone water content, storage and FAO depletion](root-zone-water-content-and-storage.md)

## Proof depends on

None.

## Sources

- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 1](https://www.fao.org/4/x0490e/x0490e04.htm): “Evapotranspiration concepts”, reference-crop, standard and non-standard crop conditions.
- The same edition, [Chapter 2, “Reference surface”](https://www.fao.org/4/X0490E/x0490e06.htm): the hypothetical reference crop's height, surface resistance, albedo and extensive well-watered surface.
- The same edition, [Chapter 6, “ETc: single crop coefficient (Kc)”](https://www.fao.org/4/x0490e/x0490e0b.htm): equation (58), “Crop coefficient” and Table 12 with its stated conditions and adjustments.
- The same edition, [Chapter 8, “ETc under soil water stress conditions”](https://www.fao.org/4/x0490e/x0490e0e.htm): equations (80)–(81) and their dual/single-coefficient caveat; “Water stress coefficient”, equation (84).
