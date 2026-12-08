# Regret for costs in `(a, b)`

Let `a < b`, `η > 0`, and let every cost of the `T` rounds
lie in `[a, b]`. Hedge run on the normalized losses from unit initial weights, with learning rate
`η`, pays at most `(b - a) (log n / η + η T / 8)` more than every expert `i`.
