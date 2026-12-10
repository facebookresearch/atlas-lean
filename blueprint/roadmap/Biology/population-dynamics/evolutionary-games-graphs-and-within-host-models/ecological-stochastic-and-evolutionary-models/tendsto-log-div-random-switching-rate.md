# Almost sure growth rate of the two-patch model with random switching times

Let
`0 < ε < 1` and `m > 0`, and let the durations `S₀, S₁, …` be independent, identically
distributed random variables on a probability space, with `S₀ ≥ 0` almost surely, finite mean
and `P(S₀ = 0) = 0`; let `μ` be the law of `S₀`. Then there is exactly one stationary log-ratio
law `ν` (`IsStationaryLogRatioLaw m μ ν`, which includes concentration on
`[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]`). Moreover, for every initial value with
`x₁(0) > 0` and `x₂(0) > 0`, almost surely the model with growth rates `u(t) - ε` and
`-u(t) - ε`, where `u` is the switching signal of the durations (`durationSignal`), has a
solution with that initial value, and every such solution has
`(1/t) log x₁(t) → randomSwitchingRate ε m μ ν` and `(1/t) log x₂(t) → randomSwitchingRate ε m μ ν`
as `t → ∞`.

Benaïm, Lobry, Sari and Strickler take durations `S₁, S₂, …` of a law `μ` on `[0, ∞)` with
finite mean and `μ {0} = 0`, and state the limit of `U(t) / t` with `U = (1/2) log (x₁ x₂)`
(their Proposition 2.12).

## Sources

- Benaïm, Lobry, Sari and Strickler (2023), Remark 1, Lemma 2.11, Proposition 2.12 and Appendices H and I.
