# Reference evapotranspiration

Reference evapotranspiration fixes a standardized, adequately watered surface so that crop-water calculations use a common climatic reference rather than the actual water loss of each crop.

For a specified site and day, **reference evapotranspiration** $ET_o$ is the evapotranspiration rate, in mm/day, of FAO-56's hypothetical reference crop with height 0.12 m, fixed bulk surface resistance 70 s/m, and albedo 0.23. The reference resembles an extensive surface of actively growing green grass of uniform height that completely shades the ground and has adequate water.

This description fixes the reference surface, not a mathematical function or a crop-specific water loss. Rates are equivalent water depth per unit horizontal area per day. The crop models in this route take a supplied real value $ET_o\ge0$ in mm/day; this exposition explains what that input represents.

## Interpretation

FAO describes $ET_o$ as the evaporating power of the atmosphere at a particular place and time, without reference to the water loss of a particular crop or soil. Crop type and soil-water stress enter the subsequent crop model, not a change to the hypothetical reference surface.

A real grass field matches the reference only approximately. An observed actual crop-ET loss cannot be replaced by $ET_o$ without an additional crop-response model.

## Scope

FAO selects its Penman–Monteith method to determine this reference rate from weather data. This exposition explains the physical reference without specifying that calculation algorithm or claiming that an arbitrary estimator is exact. The [standard-crop model](standard-crop-evapotranspiration.md) and [dual-coefficient adjusted-ET model](dual-coefficient-adjusted-evapotranspiration.md) each define their own mathematical function of a supplied reference-ET input; neither requires a particular weather-to-ET estimator.

## Depends on

None.

## Proof depends on

None.

## Sources

- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 2, “Reference surface”](https://www.fao.org/4/X0490E/x0490e06.htm): the reference crop's numerical characteristics and the selection of the FAO Penman–Monteith method.
- The same edition, [Chapter 1, “Evapotranspiration concepts”](https://www.fao.org/4/x0490e/x0490e04.htm): reference-crop versus standard and non-standard crop evapotranspiration.
