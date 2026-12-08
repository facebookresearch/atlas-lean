# Poisson Term

The term `ρ x - r log(ρ x)` of objective (2) for one interval: `r` reads, `ρ` expected reads per
copy (in the source `ρ_j = λ_j / τ = N L_j / (L_R τ)`, with `N` concordant reads in all, interval
length `L_j`, reference length `L_R` and `τ` expected copies of an interval in a non-rearranged
sample) and multiplicity `x`. Lean's `log 0 = 0` makes it `0` at `ρ x = 0`, where the Poisson
probability of `r > 0` reads is zero (`poissonProbMeasure_zero_real_singleton`). Where `ρ x > 0` or
`r = 0`, it equals `-log P(r | ρ x) - log r!` (`neg_log_poissonProbMeasure_real_singleton`).
