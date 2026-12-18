# The one-shot transparent game as a two-player strategic game

The one-shot transparent
game with payoffs `R`, `S`, `T`, `P` and visibility probabilities `p₁`, `p₂` (Unakafov et al.
2020, equation (1); its Nash equilibria are those of Definition 1). Player `0` (the source's
player 1) uses the strategy `σ 0` and sees the partner's choice with probability `p₁`; player
`1` (the source's player 2) uses `σ 1` and sees the partner's choice with probability `p₂`.
Player `0`'s payoff is `expectedPayoff R S T P p₁ p₂ (σ 0) (σ 1)` and player `1`'s is
`expectedPayoff R S T P p₂ p₁ (σ 1) (σ 0)`, so a Nash equilibrium (`StrategicGame.IsNash`) is a
strategy pair from which neither player gains by switching alone to another strategy.
