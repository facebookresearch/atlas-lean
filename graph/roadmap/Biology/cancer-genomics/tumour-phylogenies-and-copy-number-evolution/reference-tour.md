# Reference Tour

The steps of the reference chromosome from `s_1` to the end `t_j` of interval `j`:
`s_1 → t_1 → s_2 → ⋯ → s_j → t_j`, through the interval edges and the reference edges between them,
as steps of `G_μ` for `μ = referenceMultiplicity`. For the last interval it is an alternating
Eulerian tour (`isAlternatingEulerianTour_referenceTour`).
