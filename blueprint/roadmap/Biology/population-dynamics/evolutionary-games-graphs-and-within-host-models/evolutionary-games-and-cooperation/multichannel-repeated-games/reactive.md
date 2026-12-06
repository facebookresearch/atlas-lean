# Reactive strategy in a multichannel game

For cooperation probabilities
`p k a ∈ [0, 1]`, one for each game `k` and each action profile `a : Fin m → Bool` of the
co-player, and a first move `p₀ k ∈ [0, 1]`, `reactive p p₀` cooperates in round `0` in game `k`
with probability `p₀ k`, and in round `t + 1` with probability `p k a`, where `a` is the co-player's
profile in round `t`; it decides independently in each game, so it plays the profile `x` with
probability `∏ k, (q k if x k, 1 - q k otherwise)` for these probabilities `q k`. The family `p` is
an element of the set `𝓡_L` of linked reactive strategies; one with `p k a` depending only on `a k`
is an unlinked reactive strategy.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885, Methods, "Multichannel games", Eqs. (6)–(7), and Supplementary Note 2, Eqs. (4)–(6) and (10)–(11), where the first move is left unspecified.
