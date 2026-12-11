# The skygrid factor of an interval in the variable-size coalescent form

For an interval `I`
with `I.start ≤ I.stop` and `n` lineages, the product `intervalLikelihood x γ I`, over the grid
cells `k`, of the factors `(C(n, 2) / exp (γ k)) ^ δ_k * exp (-C(n, 2) Δ_k / exp (γ k))` is
`(C(n, 2) / N_e(I.stop)) ^ δ * exp (-C(n, 2) ∫_{I.start}^{I.stop} dt / N_e(t))`. Here the cell of a
time `t` is the number of grid points `x i < t`; `Δ_k` is the length of the part of
`(I.start, I.stop]` in the cell `k`; `δ_k = 1` if `I` ends in a coalescence and `I.stop` lies in the
cell `k`, `δ_k = 0` otherwise; `N_e(t) = popSize x γ t = exp (γ (cell x t))`; and `δ` is `1` if `I`
ends in a coalescence and `0` otherwise.
