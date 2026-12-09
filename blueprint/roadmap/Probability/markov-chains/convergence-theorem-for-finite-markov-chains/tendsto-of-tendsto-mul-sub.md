# Asymptotically invariant stochastic matrices tend to the stationary rows

Let `P` be a
square real matrix on a finite type `S` whose only stationary distribution is `π`: every
`w : S → ℝ` with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Let `l` be a filter on a type
`α` and `C : α → Matrix S S ℝ` such that `C a` is row-stochastic eventually along `l` and
`C a * P - C a → 0` along `l`. Then `C a` tends along `l` to the matrix all of whose rows are `π`.
`P` need not be stochastic.

## Sources

- derived here, by compactness: each cluster point `L` of `C` along `l` is row-stochastic (`isCompact_rowStochastic`) and satisfies `L * P = L`, so each row of `L` is a stationary distribution, hence `π`.
