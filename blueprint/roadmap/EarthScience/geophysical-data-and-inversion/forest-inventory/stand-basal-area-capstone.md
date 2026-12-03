# A stand estimate from the Georgia longleaf pine map

How much longleaf pine basal area is there per hectare on the mapped site? Use a sample first, then uncover the rest of the map to check the estimate. The field data are real; the grid, strata and sampling exercise are teaching choices, not the original study design.

## Start with the tree map

Platt, Evans and Rathbun's `longleaf` data contain 584 recorded longleaf pines in a 200 m by 200 m rectangle. Coordinates are meters and the marks are DBH in centimeters. Use **all recorded pines**, not just trees above the package's adult threshold. The smallest recorded DBH is 2.0 cm; that observation does not establish the field crew's inclusion threshold. The package description identifies the study but does not give the measurement date. The target is the basal area of these recorded pines per hectare of this 4 ha window, not all species and not southern Georgia.

Tile the map into sixteen 50 m by 50 m cells of 0.25 ha each. Number columns and rows from zero, west to east and south to north. Cell ID is four times the row plus the column. An internal grid line goes to the cell on its east or north; coordinates of 200 m stay in the last column or row. Thus every recorded stem has exactly one cell. Make the westernmost column (1 ha, four cells) one stratum and the rest (3 ha, twelve cells) the other.

## Estimate before seeing the full tally

Draw two different cells uniformly without replacement in **each** stratum, independently between strata. The draw below is one possible outcome. To reproduce it, use Python's `random.Random(251)` to sample two cell IDs from the sorted west list and then two from the sorted east list, without resetting the generator. For each plot sum the **squared individual diameters**, convert that sum to basal area by multiplying by $\pi/40000$, then divide by 0.25 ha. The squared-diameter sums in the table are exact for these records. Use them for the calculation; the density column is rounded for display.

| Stratum | Cell | Recorded stems | Sum of squared DBHs (cm²) | Plot density (m²/ha) |
| --- | ---: | ---: | ---: | ---: |
| West | 8 | 36 | 57,383.31 | 18.0275 |
| West | 12 | 34 | 55,518.75 | 17.4417 |
| East | 9 | 46 | 43,039.84 | 13.5214 |
| East | 13 | 50 | 33,420.61 | 10.4994 |

West averages 17.7346 and east 12.0104 m²/ha. Weight those means by the **mapped** stratum shares, not by the equal numbers of sampled plots:

$$
\hat b=\tfrac14\bar y_W+\tfrac34\bar y_E\approx13.4414\ \mathrm{m^2/ha}.
$$

The corresponding stand total is $4\hat b\approx53.7658$ m². The within-stratum sample variances are 0.17156 and 4.56615 in squared density units. Apply the [stratified sampling variance](stand-sampling-and-uncertainty.md), retaining the two distinct sampling fractions:

$$
\widehat V=(1/4)^2(1-2/4)s_W^2/2+(3/4)^2(1-2/12)s_E^2/2.
$$

This gives 1.07287 in squared density units, or an estimated standard error of **1.0358 m²/ha**. This is not a 95% error bound. One vote per sampled plot gives **14.8725 m²/ha**. That is the density on the sampled hectare, half of which lies in the west; only a quarter of the stand does. Equivalently, use the [inclusion-weighted total](../../../Probability/statistical-estimation/finite-population-survey-sampling/horvitz-thompson-total.md): each sampled west plot total represents two cells, each east plot total six. Divide that total by four hectares to recover the same stand estimate.

## Open the rest of the map: the unequal-area test

Now regard each entire strip as one fully tallied plot. All 143 west stems sum to **17.76153 m²**; all 441 east stems sum to **30.67601 m²**. One hectare and three hectares therefore have densities 17.76153 and 10.22534 m²/ha. Pretending those two plots have equal area gives **13.99343 m²/ha**, even though nothing is missing. Adding basal areas first gives

$$
b_{\rm map}=(17.76153+30.67601)/(1+3)\approx12.10938\ \mathrm{m^2/ha}.
$$

This is the full-map reference, not another sample estimate. Splitting the eastern strip into three 1 ha pieces cannot change it: neither the 48.43754 m² of recorded basal area nor the 4 ha changes. The sample estimate of **13.4414 m²/ha** need not equal this value on one draw. Unbiasedness describes repeated draws under the design, not exact recovery on every trip.

## Sources

- `spatstat.data`, [“Longleaf Pines Point Pattern,” Description, Format and Source](https://search.r-project.org/CRAN/refmans/spatstat.data/html/longleaf.html); [fixed data file](https://github.com/spatstat/spatstat.data/blob/2d8f2f6b88de304bfb1bcf10df5dbde4a0c34e49/data/longleaf.rda). The two strip totals and four plot tallies above use the stored `x`, `y` and `marks`, without fitting a spatial model.
- University of Minnesota Duluth, [“Sampling Trees,” “Basal Area” and its metric worked calculation](https://wormwatch.d.umn.edu/research/research-methods/sampling-trees), for turning diameter into cross-sectional area.
- Penn State, STAT 506, [§6.1, “Estimating the Population Total,” stratified mean and variance equations following Example 6.1](https://online.stat.psu.edu/stat506/Lesson06); [§3.3, Definition 3.2](https://online.stat.psu.edu/stat506/Lesson03), for checking the same total with inverse inclusion probabilities.
- NIST, [*Dataplot Reference Manual*, “Weighted Mean,” equation (2-20)](https://www.itl.nist.gov/div898/software/dataplot/refman2/ch2/weigmean.pdf), specialized to plot densities with surveyed areas as weights.
