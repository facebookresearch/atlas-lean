# Effective memory-one strategies with errors are fully stochastic

Let `0 < ε < 1` and let
`p` be a real vector, indexed by any type `ι`, with every entry in `[0, 1]`. Then every entry
`(1 - ε) p_i + ε (1 - p_i)` of `withErrors ε p` lies in the open interval `(0, 1)`.

## Sources

- derived here, as `(1 - ε) p_i + ε (1 - p_i)` and `1 - ((1 - ε) p_i + ε (1 - p_i))` are at least `min ε (1 - ε) > 0`. P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, Methods, and M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications 14 (2023), 4153, Results, play strategies with errors this way.
