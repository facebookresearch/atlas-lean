# Self-cooperative strategy in a multichannel game

A strategy `σ` is self-cooperative in
every game when, for every game `k` and every `η > 0`, there is `ε₀ > 0` such that for every error
rate `0 < ε < ε₀` the average cooperation rate in game `k` of player I using `σ` against player II
using `σ`, both with implementation errors at rate `ε` (`withErrors`), over the first `n` rounds is
at least `1 - η` for all large `n`.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885, Methods, "Analytical results for reactive strategies", and Supplementary Note 3, which ask that the cooperation rate of the strategy against itself in game `k` tend to `1` as `ε → 0`. Bounding the averages over the rounds from below, rather than taking their limit, is the form chosen here.
