# Screening Run

A run of `rounds` rounds of residual screening and SCAD fitting: selected sets
`S₀ = ∅, S₁, …, S_rounds` and coefficient vectors such that, in round `k`, with `r` the residual
of `y` after orthogonal projection onto the span of the all-ones vector and the columns of `Z` in
`S_k`, and `T = screen Z r significant S_k`, the round's coefficient vector vanishes outside `T`
and minimizes `scadObjective Z r lam gamma T` over the vectors vanishing outside `T`, and
`S_{k+1}` is `S_k` together with the `j ∈ T` whose coefficient is nonzero; together with the
union `U` of the selected sets and the value of `mixedModelEstimator` at `U`, the columns of `X`
in `U`, `fixedEffectDesign C` and `rawTrait`.
