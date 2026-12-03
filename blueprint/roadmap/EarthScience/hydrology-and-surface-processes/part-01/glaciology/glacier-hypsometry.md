# Mapping the glacier into elevation bands

Glacier hypsometry answers a different question from a stake: how much of the glacier lies within each elevation interval? A densely instrumented tongue can occupy a small fraction of the map; the number of stakes is not its area.

## The geometry of a survey

Choose a dated glacier outline, a surface elevation map in a common datum, and units of horizontal map area. Intersect the outline with successive elevation intervals. Assign a shared edge to just one interval, for example by including the lower boundary of each interval and the very highest elevation in the last one. The resulting bands must cover the mapped glacier without overlap. Disconnected pieces at the same elevation belong to the same band.

For a finite, nonempty set of occupied bands, write $A_i>0$ for the planimetric area of band $i$. Exclude only bands with zero mapped area, not bands that lack a stake. The total area and the fraction represented by each band are

$$
A=\sum_i A_i,\qquad w_i=A_i/A.
$$

The fractions sum to one. Use the horizontal footprint, not the larger surface area obtained by tracing each slope. The [surveying example on map cells](../../../geophysical-data-and-inversion/coordinates-mapping-and-surveying/README.md#when-does-counting-cells-measure-land-area) shows why cell counts alone only work for equal-area cells, with appropriate treatment of cells cut by the outline. A band without a stake still belongs in the area denominator; its balance is missing, not zero.

## Which surface is the question about?

A **conventional** balance uses geometry appropriate to the observation period. A **reference-surface** balance asks what the balance would have been on the topography of a stated reference date. It fixes elevations as well as the outline, so it requires estimates on that reference surface. Reusing an old area denominator with point balances at new elevations does not accomplish this. The distinction matters if a low tongue retreats or the surviving ice thins: both the areas assigned to elevation bands and the elevations at which balance is evaluated can change.

## Depends on

None.

## Proof depends on

None.

## Sources

- Cogley et al., [*Glossary of Glacier Mass Balance and Related Terms* (2011), “Area-altitude distribution,” p. 25](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=35), and [“Hypsometry,” p. 51](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=61). The finite-band fractions normalize the tabulated areas by their sum.
- Elsberg et al., [“Quantifying the effects of climate and surface change on glacier mass balance,” section “Definition of the conventional and reference-surface glacier-wide balance rates,” equations (2)–(5)](https://www.cambridge.org/core/journals/journal-of-glaciology/article/quantifying-the-effects-of-climate-and-surface-change-on-glacier-mass-balance/1D22241CE9685C1DE7981F5BDCBD1B9D), for the actual and reference area distributions, the map-plane projection and evaluating balance on the corresponding surface. See also Cogley et al., [“Conventional balance,” p. 32](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=42), and [“Reference-surface balance,” p. 77](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=87).
