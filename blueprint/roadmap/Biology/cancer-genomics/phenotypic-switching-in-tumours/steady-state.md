# The positive steady state

`(N̄₁, N̄₂, K̄) = (K̄ e^α R / (1 + R), K̄ e^α / (1 + R), K̄)` at
the doses `u, v`, with `K̄ = Params.capacity u v`, `α = Params.logRatio u` and `R = Params.ratio u`,
so that `N̄₁ = R N̄₂` (`Params.steadyState_zero_eq`) and `N̄₁ + N̄₂ = K̄ e^α`
(`Params.steadyState_add`). The source's equation (2) prints the two tumour coordinates
interchanged; this order is the one its equations (5) and (6) give (a derived correction).

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equations (2), (5) and (6).
