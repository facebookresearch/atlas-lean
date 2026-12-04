# Forward equations of the immigration–death chain

For an immigration rate `κ`, a
per-capita death rate `γ` and an initial state `m₀`, a family `p : ℝ → ℕ → ℝ` of weights on the
states solves the Kolmogorov forward equations of the immigration–death chain started at `m₀` when
`p 0 n` is `1` for `n = m₀` and `0` otherwise, and, for every state `n` and every time `t ≥ 0`, the
function `s ↦ p s n` has derivative `immigrationDeathFlow κ γ (p t) n` at `t` within `[0, ∞)`, a
right derivative at `t = 0`. Here `immigrationDeathFlow κ γ u n` is
`κ u(n - 1) + γ (n + 1) u(n + 1) - (κ + γ n) u(n)`, with no term `κ u(n - 1)` at `n = 0`: the
chain moves `n → n + 1` at rate `κ` and `n → n - 1` at rate `γ n`.

## Sources

- not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, which names the chain by its birth rate and per-capita death rate and refers to its Supplemental Material for its stochastic population model. Encoding the equations as this predicate, with derivatives within `[0, ∞)`, is original to this formalization.
