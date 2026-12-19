# Growth phases of a batch culture

This node describes the standard four-phase model of bacterial batch-culture growth. In a closed (batch) culture, where
no nutrients are added and most waste is not removed, the logarithm of the number of live cells plotted against time
is commonly described using four phases. In the **lag phase** after inoculation into fresh medium the number changes little,
while cells can be metabolically active and grow larger. In the **log (exponential) phase** cells divide by binary
fission and their number increases exponentially, with a generation time fixed by the organism and the conditions
(nutrients, temperature, pH); in the idealized description they have a constant per-capita growth rate. In the
**stationary phase** nutrient depletion, accumulation of waste and, for aerobes, depletion of oxygen slow growth until
the number of live cells reaches a plateau. In the **death (decline) phase** dying cells outnumber dividing ones and
the viable count falls, exponentially in the source's simple description.

The phases describe a textbook batch-culture pattern, not a required sequence for every culture: their durations and
levels depend on the medium, inoculum and environment. A continuous culture such as a
[chemostat](../../../population-dynamics/species-interactions-and-chemostats/chemostat/README.md) can sustain cellular growth while dilution holds the population
density approximately steady. The [generation-time model](generation-time.md) describes a positive, constant population
doubling rate rather than the net density change in such a steady chemostat.

## Depends on

## Proof depends on

## Expansion

A good expansion states a model of batch growth from a refereed source, with a substrate-limited growth term for the
transition into the stationary phase and a death term, its parameters and their domains, and derives in the model the
exponential phase as the regime of constant per-capita growth rate. The lag phase needs its own mechanism in such a
model; a model that does not represent it says nothing about it.

## Sources

- N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster, *Microbiology*, OpenStax, 2016: Section 9.1, How Microbes Grow, "The Growth Curve" (closed or batch culture; lag, log, stationary and death phases and their causes; the chemostat as continuous culture), <https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow>.
