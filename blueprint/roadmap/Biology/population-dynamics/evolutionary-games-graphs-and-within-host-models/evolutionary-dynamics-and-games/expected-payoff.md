# Expected payoff in the one-shot transparent game

The expected payoff `E(s, s')` of a
player using the strategy `s` against a partner using `s'` in the one-shot transparent game
(Unakafov et al. 2020, equation (1)), when the player sees the partner's choice with
probability `p₁` and the partner sees the player's choice with probability `p₂`. The payoffs
are `R` for `A₁` against `A₁`, `S` for `A₁` against `A₂`, `T` for `A₂` against `A₁` and `P`
for `A₂` against `A₂`:

`E(s, s') = (1 - p₁ - p₂) u(s₁, s'₁)`
`  + p₂ s₁ (s'₂ R + (1 - s'₂) S) + p₂ (1 - s₁) (s'₃ T + (1 - s'₃) P)`
`  + p₁ s'₁ (s₂ R + (1 - s₂) T) + p₁ (1 - s'₁) (s₃ S + (1 - s₃) P)`,

with `u(a, b) = a b R + a (1 - b) S + (1 - a) b T + (1 - a) (1 - b) P`. The formula is defined
for all real `p₁` and `p₂`; it is an expected payoff when `p₁, p₂ ≥ 0` and `p₁ + p₂ ≤ 1`.
