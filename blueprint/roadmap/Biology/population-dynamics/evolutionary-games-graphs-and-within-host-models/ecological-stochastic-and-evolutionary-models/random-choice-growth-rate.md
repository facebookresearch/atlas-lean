# Inflation of the two-patch model under random choices of the growth rates

Let
`0 < ε < 1` and `p₁, p₂ ∈ (0, 1)`, and let `z₁ⁿ` and `z₂ⁿ` (`n ≥ 0`) be independent random
variables with values in `{-1, 1}` on a probability space, with `P(z₁ⁿ = 1) = p₁` and
`P(z₂ⁿ = 1) = p₂`. For `T > 0`, on `[nT, (n + 1)T)` the first patch has growth rate `z₁ⁿ - ε`
and the second `z₂ⁿ - ε`. There is `Λ(m, T)` such that, for all `m > 0`, `T > 0` and initial
values with `x₁(0) > 0` and `x₂(0) > 0`, almost surely the model has a solution with that
initial value, and every such solution has `(1/t) log x₁(t) → Λ(m, T)` and
`(1/t) log x₂(t) → Λ(m, T)` as `t → ∞`. With `χ = p₁ (1 - p₂) + p₂ (1 - p₁) + p₁ + p₂ - 1 - ε`:
if `χ < 0`, then `Λ(m, T) < 0` for all `m > 0` and `T > 0`; if `χ > 0`, there is `m* > 0` such
that for every `m ∈ (0, m*)` there is `T*` with `Λ(m, T) > 0` for all `T ≥ T*`.

Benaïm, Lobry, Sari and Strickler state the limit of `U(t) / t` with
`U = (1/2) log (x₁ x₂)` (their Proposition 2.15) and do not treat the case `χ = 0`.

## Sources

- Benaïm, Lobry, Sari and Strickler (2023), Lemma 2.14 and Propositions 2.15 and 2.16.
