# Behaviour strategy in a multichannel game

In a game of `m` channels, a strategy gives,
for every round `t`, every history `h = (ω₀, …, ω_{t-1})` of the outcomes of the earlier rounds
and every action profile `a : Fin m → Bool`, the probability `play t h a` of playing `a` in round
`t`: the values are nonnegative and sum to `1` over the profiles. Each outcome
`ωᵢ : Fin m → Fin 4` records the outcome of every game, `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`,
with the strategy's own action first, and `a k = true` means cooperation in game `k`.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885, Supplementary Note 2 and Supplementary Note 3 (strategies that may depend on the whole history). Letting a player correlate its actions across the games is a generalization made here: in the source, players decide independently for each game.
