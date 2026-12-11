# Proposition 2.3, first formula

Let `I E t` be the number of infected in a group at time
`t` when the number of PrEP users is `E`, with time derivative `I' E t`, so that the incidence is
`I' E t + μ * I E t`. Assume that for every `E`: `I E` has derivative `I' E t` at every `t`
between `0` and `T`, `I' E` is interval integrable on `[0, T]`, and `I E 0 = I E₀ 0`. Assume that
`E ↦ I E T` has derivative `g T` and `E ↦ ∫ t in 0..T, I E t` has derivative
`∫ t in 0..T, g t` at `E₀`, and that `g T + μ * ∫ t in 0..T, g t ≠ 0`. Then the number needed
to treat for the cumulative incidence `E ↦ ∫ t in 0..T, (I' E t + μ * I E t)` tends to
`-T / (g T + μ * ∫ t in 0..T, g t)` as the increment tends to `0` (increments `≠ 0`). Here `g`
plays the role of the source's `γ^k_j / S_k = ∂I_j/∂E_k`, the derivative of the infected number
`I_j` of group `j` in the number `E_k` of PrEP users of group `k`.
