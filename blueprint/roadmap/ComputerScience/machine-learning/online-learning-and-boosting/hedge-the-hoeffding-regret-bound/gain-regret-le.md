# Regret for gains in `(a, b)`

Let `a < b`, `η > 0`, and let every gain of the `T` rounds
lie in `[a, b]`. The gains `g` are run as the costs `-g ∈ [-b, -a]`, that is as the normalized
losses `(b - g) / (b - a)`, by Hedge from unit initial weights with learning rate `η`. Against
every expert `i`, expert `i`'s total gain minus the gain collected by the algorithm
(`algGain`) is at most `(b - a) (log n / η + η T / 8)`; the bound against the best expert
follows by taking `i` to be that expert.
