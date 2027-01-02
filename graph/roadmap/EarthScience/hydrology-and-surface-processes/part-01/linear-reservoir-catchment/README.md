# Linear-reservoir catchment

- [Storage of a linear reservoir with constant inflow](linear-reservoir-storage.md)
- [The reservoir storage at time zero is the initial storage](storage-initial.md)
- [The storage profile solves the linear-reservoir equation](has-deriv-at-storage-solution.md)
- [Integrated water budget of a linear reservoir](integrated-water-budget.md)
- [With nonzero recession, storage equals the one-compartment amount](linear-reservoir-storage-eq-amount.md)
- [Nonnegative inflow and initial storage keep the storage nonnegative](linear-reservoir-storage-nonneg.md)
- [Storage starting at or below the steady storage stays there](linear-reservoir-storage-le-steady.md)
- [Storage starting at or above the steady storage stays there](steady-le-linear-reservoir-storage.md)
- [Storage stays within a capacity bounding initial and steady storage](linear-reservoir-storage-le-capacity.md)

## Variable inflow

- [Linear reservoir with variable inflow](linear-reservoir-with-variable-inflow.md)

## Linear reservoir with variable inflow

- [Is Reservoir Storage On](is-reservoir-storage-on.md)
- [Eq On](eq-on.md)

## Reservoir routing and operation

Beyond the continuous linear-reservoir solution, Clark's method supplies a response for
[unit-hydrograph convolution](../unit-hydrograph/discrete-convolution.md). For a pool whose
stage determines the discharge, see [level-pool routing](../level-pool-routing/level-pool-routing.md)
and its [continuity equation](../level-pool-routing/level-pool-routing-continuity.md).
The pages below separate sizing a reservoir for two cycles from finding a starting volume
that repeats. The space rule instead concerns how several reservoirs share demand.

- [Attenuation step for Clark's unit hydrograph](clark-attenuation-step.md)
- [Reservoir water balance with precipitation and evaporation](reservoir-balance-with-evaporation.md)
- [Active storage capacity for two copies of a flow record](two-cycle-active-storage.md)
- [Spill-capped storage from an arbitrary initial volume](storage-from-an-arbitrary-start.md)
- [Closed form of the period map for capped storage](period-map-capped-storage-formula.md)
- [Fixed points of the period map for capped storage](period-map-capped-storage-fixed-points.md)
- [Returning starts in two consecutive storage records](returning-starts-in-two-consecutive-storage-records.md)
- [Space rule for parallel supply reservoirs](parallel-reservoir-space-rule.md)

## Sources

- US Army Corps of Engineers, Hydrologic Engineering Center, *HEC-HMS Technical Reference Manual*,
  [Unit Hydrograph Basic Concepts](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/transform/unit-hydrograph-basic-concepts),
  page 19695410, revision 6, equation (1) and “Parametric vs. Synthetic Unit Hydrographs”.
- C. O. Clark, *Storage and the unit hydrograph*, Transactions of the American Society of Civil Engineers
  110 (1945), pp. 1419–1446 (not read; unverified).
