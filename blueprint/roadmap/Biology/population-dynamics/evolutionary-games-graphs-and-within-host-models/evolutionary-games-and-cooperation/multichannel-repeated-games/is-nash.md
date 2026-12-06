# Nash equilibrium of multichannel donation games under rare errors

A strategy `σ` is a Nash
equilibrium of the multichannel donation game with benefits `b` and costs `c` when for every
strategy `τ` and every `η > 0` there is `ε₀ > 0` such that for every error rate `0 < ε < ε₀`, with
both players subject to implementation errors at rate `ε` (`withErrors`), there is a round `N`
such that for all `n ≥ N` and `n' ≥ N` the average payoff of player II using `τ` against player I
using `σ` over the first `n` rounds is at most the average payoff of player II using `σ` against
`σ` over the first `n'` rounds plus `η`. Payoffs are the sums over the games of the per-round
payoffs `payoffTwo`, averaged over the rounds.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885, Methods, "Multichannel games" and "Analytical results for reactive strategies", and Supplementary Note 3, which ask that no strategy, of any complexity, earn more against `σ` than `σ` earns against itself. Taking this in the limit of rare errors, with averages over the rounds compared from some round on, is the form chosen here.
