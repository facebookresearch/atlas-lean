# The tuned bound for gains in `(a, b)`

Let `a < b`, `n ≥ 2` experts and `T ≥ 1` rounds whose
gains all lie in `[a, b]`. Run as in `gainRegret_le` from unit initial weights with the tuned rate
`η = √(8 log n / T)`, the algorithm's gain falls short of every expert `i`'s total gain by at most
`(b - a) √(T log n / 2)`.
