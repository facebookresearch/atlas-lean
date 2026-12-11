# A stand estimate from the Georgia longleaf pine map

How much longleaf pine basal area is there per hectare on the mapped site? Use a sample first, then uncover the rest of the map to check the estimate. The field data are real; the grid, strata and sampling exercise are teaching choices, not the original study design.

## Start with the tree map

Platt, Evans and Rathbun's `longleaf` data contain 584 recorded longleaf pines in a 200 m by 200 m rectangle. Coordinates are meters and the marks are DBH in centimeters. Use **all recorded pines**, not just trees above the package's adult threshold. The smallest recorded DBH is 2.0 cm; that observation does not establish the field crew's inclusion threshold. The package description identifies the study but does not give the measurement date. The target is the basal area of these recorded pines per hectare of this 4 ha window, not all species and not southern Georgia.

Tile the map into sixteen 50 m by 50 m cells of 0.25 ha each. Number columns and rows from zero, west to east and south to north. Cell ID is four times the row plus the column. An internal grid line goes to the cell on its east or north; coordinates of 200 m stay in the last column or row. Make the westernmost column (1 ha, four cells) one stratum and the rest (3 ha, twelve cells) the other.

## Estimate before seeing the full tally

Draw two different cells uniformly without replacement in **each** stratum, independently between strata. For each plot sum the **squared individual diameters**, convert that sum to basal area by multiplying by $\pi/40000$, then divide by 0.25 ha. Report the [stratified estimate](stand-sampling-and-uncertainty.md) of stand density with its estimated standard error, weighting the stratum means by the mapped stratum shares.

## Open the rest of the map

Then regard each entire strip as one fully tallied plot, compute the full-map density by adding basal areas before dividing by area, and compare it with the sample estimate and with an equal-weight average of the two strip densities.

## Sources

- `spatstat.data`, [“Longleaf Pines Point Pattern,” Description, Format and Source](https://search.r-project.org/CRAN/refmans/spatstat.data/html/longleaf.html); [fixed data file](https://github.com/spatstat/spatstat.data/blob/2d8f2f6b88de304bfb1bcf10df5dbde4a0c34e49/data/longleaf.rda). The exercise uses the stored `x`, `y` and `marks`, without fitting a spatial model.
- University of Minnesota Duluth, [“Sampling Trees,” “Basal Area” and its metric worked calculation](https://wormwatch.d.umn.edu/research/research-methods/sampling-trees), for turning diameter into cross-sectional area.
- Penn State, STAT 506, [§6.1, “Estimating the Population Total,” stratified mean and variance equations following Example 6.1](https://online.stat.psu.edu/stat506/Lesson06); [§3.3, Definition 3.2](https://online.stat.psu.edu/stat506/Lesson03), for checking the same total with inverse inclusion probabilities.
