# Which pavement exported less sediment?

Two equal areas of highway pavement drained to separate monitoring stations. Before choosing which design to investigate further, decide what counts as sediment export: material in the runoff samples alone, or that material plus what collected in the monitoring equipment? The answer changes the size of the difference.

## Start with the field record

Use Smith, Spaetzel and Woodford, [*Highway-runoff quality … on Interstate 95, Massachusetts, 2018–21*](https://doi.org/10.3133/sir20235127). Table 1 gives the contributing areas; [Table 13](https://pubs.usgs.gov/publication/sir20235127/full#sir20235127-t13) gives the mass by collection location. These are its **period-of-record** rows, using the **less-than-2.0 mm** column for each location. Use the reported rows rather than adding annual figures with different trench-collection intervals.

| Pavement | Area (ft²) | Runoff (kg) | Weir sump (kg) | Trench (kg) |
| --- | ---: | ---: | ---: | ---: |
| Dense-graded hot-mix asphalt (HMA) | 4,180 | 33.8 | 97.6 | 37.0 |
| Open-graded friction course (OGFC) | 4,180 | 23.2 | 46.9 | 14.5 |

The runoff column combines measured and estimated contributions as described in the table footnotes; the report assumes all sediment in that column is below 2.0 mm. Sump and trench are separate collections. Some particles could reach the trench by wind. The three-column sum is an inventory under the study's accounting convention, not a direct measurement of mass delivered to a downstream stream.

## Make the comparison

1. Use HMA as the reference. Compute the fractional reduction in the **runoff column only**, then compute it for the **sum of the three columns**. Keep the particle-size cutoff fixed. Report both percentage differences with their denominators.
2. Convert each plot area to square meters using 1 ft = 0.3048 m. What was the three-column mass per unit area over the record? Would the relative difference be the same if the plots were unequal in area?
3. The study reports median event-mean suspended-sediment concentrations of 29 mg/L for HMA and 15 mg/L for OGFC. Can those two numbers reproduce either mass comparison? Use the [event concentration](event-mean-concentration.md), the [ratio of totals](../../../../Biology/population-dynamics/structured-population-models-and-demography/life-tables-and-direct-standardization/crude-rate-central-death-rate.md), and its [share-weighted form](../../../../Biology/population-dynamics/structured-population-models-and-demography/life-tables-and-direct-standardization/crude-rate-eq-sum-population-share-mul.md) to say what is missing. For a time-resolved record, the [sampled event load](sampled-event-sediment-load.md) and the [chronological mass–volume points](runoff-mass-volume-points.md) distinguish total export from the timing of export. The published period totals alone do not identify that timing. The [two-storm worksheet](volume-weighted-multi-event-emc.md) translates category sizes and rates into runoff volumes and sediment concentrations.
4. A budget committee supplies a **hypothetical** incremental present cost of 600 monetary units per plot over the observed period, and values each kilogram of reduction in its selected inventory at 10 units. Decide whether that criterion favors a trial under each boundary. Treat the two inventories as alternatives, not benefits to add together. Write a decision memo naming one unmeasured service constraint and one observation that would make you reconsider.

## Check your result

- **Runoff only:** the difference is 10.6 kg. Relative to 33.8 kg, OGFC was about **31% lower**. Using OGFC as the denominator would answer a different question.
- **All three locations:** adding the rounded table entries gives **168.4 kg HMA** and **84.6 kg OGFC**. The difference is 83.8 kg, about **50% of the HMA total**. The source rounds its summary separately; this calculation uses the displayed components, not unrounded underlying data. Neither percentage is a universal removal efficiency.
- **Area:** each plot was approximately 388.3 m². The corresponding inventories were approximately **0.434 and 0.218 kg/m²** over the study period. A common positive area cancels in the relative comparison. With unequal areas, compare yields explicitly; raw mass and areal yield may rank sites differently.
- **Concentration is not mass:** the drop in median concentration is about 48% relative to HMA. Its proximity to the roughly 50% inventory difference is not evidence for that mass comparison: a median describes a typical event, not a volume-weighted mean. Event loads require corresponding runoff volumes and event-mean concentrations from the same events. Summing those loads still omits the separate sump and trench material. The sites also produced different numbers of monitored runoff events, so the medians are not a storm-by-storm pair.

- **Decision sensitivity:** the runoff-only benefit is 10 × 10.6 = 106 units, short of the assumed 600-unit cost. The three-location benefit is 10 × 83.8 = 838 units, exceeding that cost by 238. This reversal is a reason to define the objective before selecting a metric. If the objective is downstream damage avoided, neither calculation establishes it without a delivery and damage model. The cost and unit value are classroom assumptions, not USGS observations.

A defensible memo recommends investigating OGFC **for this sediment objective** while keeping service life, maintenance, accessibility, skid performance, construction disruption and other water-quality outcomes open. The study reports a narrowing sediment-load difference in the third year and higher study-period loads of some metals at the OGFC site. A follow-up could record runoff volume and sediment mass by event, maintenance dates, permeability over time, and costs on comparable sections. A smaller sediment inventory alone establishes neither life-cycle value nor downstream benefit.

**Assessment:** 4 points for the two mass boundaries and denominators; 2 for units and area normalization; 2 for explaining why the medians cannot supply loads; 2 for a bounded recommendation and a measurement that could change it. A correct percentage with an unnamed boundary earns no interpretation credit.
