# Water-stress-adjusted evapotranspiration: dual-coefficient model

The dual-coefficient model estimates actual crop evapotranspiration by applying soil-water stress to the transpiration component, separately from soil evaporation.

For one field and one common time step, let the [reference evapotranspiration](reference-evapotranspiration.md) input be $ET_o\ge0$ in mm/day. Let $K_{cb}\ge0$ be the dimensionless basal crop coefficient, $K_e\ge0$ the dimensionless soil-evaporation coefficient, and $K_s\in[0,1]$ the [root-zone water-stress coefficient](root-zone-water-stress-coefficient.md) on its stated domain. Define the **dual-coefficient adjusted crop evapotranspiration rate** by

$$
ET_{c,\mathrm{adj}}^{\mathrm{dual}}(ET_o,K_s,K_{cb},K_e)
=(K_sK_{cb}+K_e)ET_o.
$$

Its units are mm/day. The coefficients and reference rate describe the same time step and field conditions. This is FAO-56 (1998), Chapter 8, equation (80), used as a soil-water-stress model; it is not an identity for an independently observed actual water loss.

## Reference, standard and actual quantities

[Reference ET](reference-evapotranspiration.md) describes the standardized hypothetical grass surface. [Standard-crop ET](standard-crop-evapotranspiration.md) describes a non-stressed crop under its specified reference conditions. Neither may simply replace an observed actual-ET loss in a water budget.

The dual model's output estimates actual crop ET under the model assumptions. Actual ET can instead be supplied by observation or another justified estimator. Equating an observation with this prediction is an additional modeling claim. Soil-water stress is only one cause of non-standard crop conditions.

Here $K_s$ scales the modeled transpiration part $K_{cb}ET_o$, not the soil-evaporation part $K_eET_o$. FAO describes this distinction as generally more valid than scaling all ET.

## Remark: a different single-coefficient approximation

FAO equation (81) instead uses a single crop coefficient $K_c\ge0$. To distinguish its output from the dual model, write

$$
ET_{c,\mathrm{adj}}^{\mathrm{single}}=K_sK_cET_o.
$$

FAO says this alternative gives reasonable results where soil evaporation is a small part of crop ET. It is not a second defining equation for $ET_{c,\mathrm{adj}}^{\mathrm{dual}}$, and the two outputs need not agree for arbitrary coefficient choices. The [standard-crop model](standard-crop-evapotranspiration.md) explains the meaning and conditions of $K_c$.

## Time-aligned amounts

For a step of length $\Delta t_i>0$ days with constant representative rates and coefficients, the modeled water amount is the dual rate times $\Delta t_i$. Sum these amounts over the chosen interval. For continuously varying inputs, integrate the pointwise modeled rate instead. Multiplying separate interval averages of coefficients and reference ET need not reproduce the sum or integral of their products.

Every actual/standard ET comparison used for a yield calculation must cover the same period. Crop coefficients and the stress response supply empirical/model information beyond conservation; the balance does not determine them. Estimating response parameters is a graduate continuation.

## Depends on

- [Reference evapotranspiration](reference-evapotranspiration.md)
- [Root-zone water-stress coefficient](root-zone-water-stress-coefficient.md)

## Proof depends on

None.

## Sources

- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 8, “ETc under soil water stress conditions”](https://www.fao.org/4/x0490e/x0490e0e.htm): opening discussion and equations (80)–(81), including the dual/single-coefficient caveat; “Water stress coefficient”, equation (84).
- The same edition, [Chapter 1, “Evapotranspiration concepts”](https://www.fao.org/4/x0490e/x0490e04.htm): reference-crop, standard and non-standard crop conditions.
