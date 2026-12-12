# Complete Fixation

The **complete-graph closed form** `((N - 1) / N) ((1 - r⁻¹) / (1 - r^{-(N-1)}))`, via
`moranFixation`. For `r > 0`, `r ≠ 1` and `N ≥ 2` it is the death-Birth fixation probability
`ρ_{K_N}(r)` on the complete graph (Allen et al. 2020, Eq. (1); not proved here). The definition is
total: at `r = 1` the convention `0 / 0 = 0` gives `0`, not the neutral value `1/N`.
