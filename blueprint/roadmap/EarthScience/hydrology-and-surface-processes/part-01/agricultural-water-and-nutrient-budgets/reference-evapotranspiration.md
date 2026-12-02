# Reference evapotranspiration

Reference evapotranspiration fixes a standardized, adequately watered surface so that crop-water calculations use a common climatic reference rather than the actual water loss of each crop.

For a specified site and day, **reference evapotranspiration** $ET_o$ is the evapotranspiration rate, in mm/day, of FAO-56's hypothetical reference crop with height 0.12 m, fixed bulk surface resistance 70 s/m, and albedo 0.23. The reference resembles an extensive, uniformly high, actively growing green-grass surface that completely shades the ground and has adequate water.

This definition fixes the reference quantity and surface, not a crop-specific water loss. Rates are equivalent water depth per unit horizontal area per day. When $ET_o$ is supplied to the nonnegative-demand crop models in this route, those models additionally restrict the input to $ET_o\ge0$.

## Interpretation

FAO describes $ET_o$ as the evaporating power of the atmosphere at a particular place and time, without reference to the water loss of a particular crop or soil. Crop type and soil-water stress enter the subsequent crop model, not a change to the hypothetical reference surface.

A real grass field matches the reference only approximately. An observed actual crop-ET loss cannot be replaced by $ET_o$ without an additional crop-response model.

## Scope

FAO selects its Penman–Monteith method to determine this reference rate from weather data. This page defines the referenced physical quantity; it does not specify that calculation algorithm or claim that an arbitrary estimator is exact. The [standard-crop model](standard-crop-evapotranspiration.md) and [dual-coefficient adjusted-ET model](reference-and-actual-evapotranspiration.md) take reference ET as an input.

## Depends on

None.

## Proof depends on

None.

## Sources

- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 2, “Reference surface”](https://www.fao.org/4/X0490E/x0490e06.htm): the reference crop's numerical characteristics and the selection of the FAO Penman–Monteith method.
- The same edition, [Chapter 1, “Evapotranspiration concepts”](https://www.fao.org/4/x0490e/x0490e04.htm): reference-crop versus standard and non-standard crop evapotranspiration.
