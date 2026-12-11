# Discrete competitive-ability game

The game of `n` species as a `StrategicGame`, so that
`StrategicGame.IsNash` is the source's equilibrium point. Every species chooses a strategy `B` of
the discrete model (`IsStrategy`), the weight `B j ≥ 0` of each ability `x_j = j / M`; at the
profile `A`, species `k` gets the payoff
`(∑ ℓ, |A ℓ|)⁻¹ * ∑ j, A k j * (∑ i < j, ∑ ℓ, A ℓ i - ∑ i > j, ∑ ℓ, A ℓ i)`, with
`|A ℓ| = ∑ j, A ℓ j`: the encounters species `k` wins minus those it loses, against all
individuals including its own, divided by the total abundance.

## Sources

- Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021) e0254799, Definitions 1 and 3 and Eq (3).
