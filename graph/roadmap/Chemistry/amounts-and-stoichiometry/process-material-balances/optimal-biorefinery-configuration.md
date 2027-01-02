# Optimal biorefinery configuration

This node records an open direction: choosing a biorefinery configuration that is optimal for a stated burden or cost, beyond comparing
the intensities of fixed routes in a declared account.

## Depends on

- [Balances and resource intensity of two biomass separation routes](balances-and-resource-intensity-of-two-biomass-routes.md)
- [Process flowsheet with unit holdup balances for each species](species-balance-of-a-finite-flowsheet/flowsheet.md)
- [Linear program in standard inequality form](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md)

## Proof depends on

- [Whole-flowsheet species balance](species-balance-of-a-finite-flowsheet/species-balance.md)
- [Optimal points of a one-variable box program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-programs-in-one-bounded-nonnegative-varia/is-max-on-icc-iff.md)
- [Linear-programming optimality certificate](../../../Geometry/convex-geometry/linear-and-integer-optimization/feasible-pair-equal-objectives-optimal.md)

## Expansion

A model from a checked source must specify the allowed units and connections, the material balances, capacity limits and
product demand, and the burden or cost to minimize. The missing result is optimality over all admissible configurations,
not just over the flow splits on a fixed network.

## Sources

- ISO 14044:2006, Section 4.3.4.
