# Greedy shapers

A *shaper* with shaping curve $\sigma$ is a bit-processing system whose output flow always has $\sigma$ as an [arrival curve](arrival-curves.md). A shaper is a *greedy shaper* if it holds data in a buffer exactly as long as releasing it would break the constraint $\sigma$, so that every bit leaves at the earliest time the constraint allows. A *policer* with curve $\sigma$ observes the flow at its input and decides which of its bits conform to the arrival curve $\sigma$.

## Depends on

- [Arrival curves](arrival-curves.md)

## Proof depends on

None for the definitions.

## Sources

- J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for the Internet*, Lecture Notes in Computer Science 2050, Springer, 2001; online version of 2022, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>, whose numbering is used here, Section 1.5.1.
