# Edge Expansion

The edge expansion of a multigraph `H` with vertices in `V`, relative to `n`: the minimum
of `|E_H(S, V \ S)| / |S|` over nonempty `S ⊆ V` with `|S| ≤ n / 2`, where `E_H(S, V \ S)` is
the set of edges of `H` with one end in `S` and the other outside `S` (parallel edges count
separately). It is `0` when no such `S` exists.
