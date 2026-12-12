# Continuous competitive-ability game

The game of `n` species as a `StrategicGame`, so that
`StrategicGame.IsNash` is the source's equilibrium point. Every species chooses a strategy of the
continuous model (`IsStrategy`), a continuous map `f ≥ 0` on `[0, 1]`; at the profile `f`,
species `k` gets the payoff
`(∑ ℓ, F_ℓ(1))⁻¹ * ∫₀¹ f_k(x) (∫₀ˣ ∑ ℓ, f_ℓ(t) dt - ∫ₓ¹ ∑ ℓ, f_ℓ(t) dt) dx`, with
`F_ℓ(1) = ∫₀¹ f_ℓ`.

## Sources

- Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021) e0254799, Definitions 2 and 3 and Eq (4).
