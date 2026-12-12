# Constant shift of a recurrence

Let `R` be an Akra-Bazzi recurrence for
`T` with toll `g`, weights `a`, ratios `b`, children `r` and cutoff `R.n₀`, and
let `c` be a real number. If `T n + c` is positive for every `n < R.n₀`, and
`g x + c * (1 - ∑ i, a i)` is nonnegative for every `x ≥ 0` and grows
polynomially, then `n ↦ T n + c` is an Akra-Bazzi recurrence with toll
`x ↦ g x + c * (1 - ∑ i, a i)` and the same weights, ratios, children and
cutoff.
