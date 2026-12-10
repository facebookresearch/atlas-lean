# Contract Model Data

Bundles the five unconstrained fields whose intended meaning is imposed by
`flexibleMoralHazard`: `utility : ProbabilityMeasure X → WageContract X → ℝ`,
a two-place predicate `incentiveCompatible` on distribution and contract pairs,
a one-place predicate `implementable` on distributions, and two propositions
`monotoneCost` and `smoothCost`. The structure puts no constraint on them;
`flexibleMoralHazard` fixes the fields by its defining equations.
