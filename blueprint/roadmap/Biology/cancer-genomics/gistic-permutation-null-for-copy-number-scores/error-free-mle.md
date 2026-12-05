# Maximum likelihood estimates of the error-free mutual exclusivity model

**Maximum likelihood estimates of the error-free mutual exclusivity model** (Szczurek and
Beerenwinkel). Let `c` be the row counts of a pattern of `n ≥ 2` genes (`cₖ` rows with exactly
`k` ones, `0 ≤ k ≤ n`), with at least one nonempty row (`∑_{k=1}^{n} cₖ > 0`), and let
`γ̂ = (∑_{k=1}^{n} cₖ) / N` (`coverageMLE`, `N = ∑_{k=0}^{n} cₖ`) and
`δ̂ = (∑_{k=1}^{n} (k - 1) cₖ) / ((n - 1) ∑_{k=1}^{n} cₖ)` (`impurityMLE`). If `δ̂ < 1` (some
nonempty row has fewer than `n` ones, `impurityMLE_lt_one_iff`), then
`γ̂ ∈ [0, 1]`, `δ̂ ∈ [0, 1)`, the likelihood `∏ₖ pₖ ^ cₖ` of the error-free model
(`α = β = 0`) is positive at `(γ̂, δ̂)`, and `(γ̂, δ̂)` is its unique maximizer over
`γ ∈ [0, 1]`, `δ ∈ [0, 1)`: every other parameter pair has a strictly smaller likelihood. The
likelihood is `γ^M (1 - γ)^{c₀} · δ^S (1 - δ)^F` times a positive constant, with
`M = ∑_{k≥1} cₖ`, `S = ∑_{k≥1} (k - 1) cₖ` and `F = ∑_{k≥1} (n - k) cₖ`, and each of the two
factors is a binomial kernel with unique maximizer `γ̂ = M / (M + c₀)`, respectively
`δ̂ = S / (S + F)`.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Parameter estimation in the model without errors".
