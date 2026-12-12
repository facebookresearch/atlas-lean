# Growth rate and inflation thresholds of the periodic two-patch model

Let `0 < ε < 1`.
For `T > 0`, let `u` be the switching signal of half-period `T` (`switchingSignal`), and consider
the two-patch model with growth rates `u(t) - ε` and `-u(t) - ε` and dispersal rate `m`
(`IsTwoPatchSolution`). Let `Δ(ε, m, T)` be the closed form `growthRate`.

1. For `m ≥ 0` and `T > 0`, every initial value `x₀ ∈ ℝ²` has a solution, and every solution
   with `x₁(0) > 0` and `x₂(0) > 0` has `(1/t) log x₁(t) → Δ(ε, m, T)` and
   `(1/t) log x₂(t) → Δ(ε, m, T)` as `t → ∞`. Moreover `Δ(ε, 0, T) = -ε` for `T > 0`.
2. `Δ(ε, m, T) → √(1 + m²) - (m + ε)` as `T → ∞`, for `m > 0`; `Δ(ε, m, T) → -ε` as
   `T → 0⁺`, for `m ≥ 0`; and for `T > 0`, `Δ(ε, m, T) → -ε` as `m → 0⁺` and as `m → ∞`, so
   there are `m₁ > 0` and `m₂` with `Δ(ε, m, T) < 0` for `0 < m < m₁` and for `m > m₂`.
3. There is `T₀ > 0` with `Δ(ε, m, T) < 0` for all `m > 0` and `0 < T < T₀`; and for
   `0 < m < (1 - ε²) / (2ε)` there is `T* ≥ T₀` with `Δ(ε, m, T) < 0` for `0 < T < T*` and
   `Δ(ε, m, T) > 0` for `T > T*`.
4. The inflation threshold `m*(ε, T)` in the dispersal rate (`dispersalInflationThreshold`),
   the infimum of the `m > 0` with `Δ(ε, m, T) > 0`, satisfies `m*(ε, T) ∼ exp (-(1 - ε) T)` as
   `T → ∞`.

Benaïm, Lobry, Sari and Strickler define `Δ(ε, m, T)` as a time average along the periodic
solution of their equation (17), show that it is the limit of `(1/(2t)) log (x₁(t) x₂(t))`
(their Proposition 2.4), and prove the closed form as their Proposition 2.7.

## Sources

- Benaïm, Lobry, Sari and Strickler (2023), Propositions 2.4, 2.6, 2.7, 2.8, 2.9 and 2.10, and Appendices D–G.
