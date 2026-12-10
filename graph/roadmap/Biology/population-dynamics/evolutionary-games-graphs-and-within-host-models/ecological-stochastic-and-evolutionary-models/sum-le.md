# Uniform boundedness of solutions of the dual-fear SIP model

Let `d₂ ≤ d₀`, `d₃ ≤ d₁`
and `M = b₀ K / (4 min (a₀, a₁, a₂))`. Every solution `(S, I, P)` on `[0, ∞)` with
`S(0), I(0), P(0) ≥ 0` satisfies `S(t) + I(t) + P(t) ≤ max (S(0) + I(0) + P(0), M)` for every
`t ≥ 0`, and for every `ε > 0`, `S(t) + I(t) + P(t) ≤ M + ε` for all large `t`.

The source's version: for `d₂ < d₀` and `d₃ < d₁`, the solutions with positive initial densities
are uniformly bounded, with `lim sup (S + I + P) ≤ W / ξ` for constants `W, ξ > 0`.

The proof of Theorem 3.2 replaces `b₀ S / (1 + k₁ P) · (1 - (S + I) / K)` by `b₀ S (1 - S / K)`,
which fails at the states with `S > K`, `I = 0` and `P > 0`.

## Sources

- Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772v1, Theorem 3.2; the bound `b₀ S / (1 + k₁ P) · (1 - (S + I) / K) ≤ b₀ K / 4`, which holds also when `S + I > K`, and the constant `M` are derived here.
