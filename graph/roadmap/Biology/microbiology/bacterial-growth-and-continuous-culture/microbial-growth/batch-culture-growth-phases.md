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
[chemostat](../../../population-dynamics/chemostat/README.md) can sustain cellular growth while dilution holds the population
density approximately steady. The [generation-time model](generation-time.md) describes a positive, constant population
doubling rate rather than the net density change in such a steady chemostat.

## Depends on

- [Generation time in exponential growth](generation-time.md)
- [Specific growth rate of exponential growth is ln 2 over the generation time](specific-growth-rate-and-generation-time.md)

## Proof depends on

None.

## Expansion

Two parts of the phase pattern are stated on other pages. The [Gompertz growth curve](gompertz-growth-curve.md) describes
the lag, exponential and stationary phases by one sigmoid between two asymptotes, and
[its lag time and maximum rate](gompertz-lag-time-and-maximum-rate.md) are read off the tangent at its inflection point;
it is an empirical curve, with no death phase and no mechanism for the lag. The
[Monod batch model](monod-growth-and-yield-model.md), with its
[conservation law and implicit trajectory](batch-monod-conservation-and-implicit-solution.md), gives a substrate-limited
approach to a stationary biomass, with no death term and no lag.

The page on [batch Monod growth with a first-order death rate](batch-monod-growth-with-death.md), a model chosen there and
not taken from a source, derives, when the initial per-capita rate $\mu(S_0)-k_d$ is positive, an exponential growth phase in the regime in
which the substrate is large compared with the half-saturation constant and an interior maximum of the live biomass;
otherwise the biomass has its maximum at $t=0$ and no growth phase. In both cases the decline is exponential in the
sense that $\frac1t\log X(t)$ converges to a negative rate. A good
expansion still states a model of batch growth from a refereed source, with a substrate-limited growth term for the
transition into the stationary phase and a death term, its parameters and their domains, and derives in the model the
exponential phase as the regime of constant per-capita growth rate. The lag phase needs its own mechanism in such a
model; a model that does not represent it says nothing about it.

## Sources

- N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster, *Microbiology*, OpenStax, 2016: Section 9.1, How Microbes Grow, "The Growth Curve" (closed or batch culture; lag, log, stationary and death phases and their causes; the chemostat as continuous culture), <https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow>.
- R. J. Allen and B. Waclaw, "Bacterial growth: a statistical physicist's guide", arXiv:1812.04435v1 (11 December 2018), Section 3.1.1, pp. 8–11 (lag, exponential and stationary phases of a batch-culture growth curve and their usual explanations; exponential, logistic and Monod batch models, Equations (5)–(10)), <https://arxiv.org/abs/1812.04435v1>. Published as *Reports on Progress in Physics* 82(1) (2019), 016601, <https://doi.org/10.1088/1361-6633/aae546> (not read; unverified).
