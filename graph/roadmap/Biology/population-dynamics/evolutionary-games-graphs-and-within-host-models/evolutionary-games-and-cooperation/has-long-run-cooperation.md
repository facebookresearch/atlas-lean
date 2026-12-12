# Long-run cooperation probability between reactive strategies

Player 1 uses the reactive
strategy `s₁ = (p₁, q₁)` and player 2 uses `s₂ = (p₂, q₂)`, both in `[0, 1]²`: each cooperates
with probability `p` after the co-player cooperated and with probability `q` after the co-player
defected, that is, with the memory-one vectors `(p, q, p, q)`. They move simultaneously in the
repeated donation game; from an initial law `v₀` on the outcomes `CC, CD, DC, DD` (player 1's move
first), the outcome law at round `t` is `v₀ ᵥ* M ^ t` with
`M = markovMatrix (p₁, q₁, p₁, q₁) (p₂, q₂, p₂, q₂)`. The real `c` is the long-run probability
that `s₁` cooperates against `s₂` when, from every initial law `v₀`, player 1's probability of
cooperating at round `t`, the weight of `CC` and `CD`, tends to `c` as `t → ∞`.

## Sources

- the cooperation rate `C(S, S')` of a reactive strategy against another in Tkadlec, Hilbe and Nowak (2023), main text, "Model Framework", and SI Appendix, Supplementary Note 2, "Formula for the cooperation rate". Reading it as a limit from every initial law, as in `ReactiveDonationGame.tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one`, is a choice made here.
