# The tuned bound for costs in `(a, b)`

Let `a < b`, `n ≥ 2` experts and `T ≥ 1` rounds whose
costs all lie in `[a, b]`. Hedge run on the normalized losses from unit initial weights, with the
tuned rate `η = √(8 log n / T)`, pays at most `(b - a) √(T log n / 2)` more than every expert
`i`.
