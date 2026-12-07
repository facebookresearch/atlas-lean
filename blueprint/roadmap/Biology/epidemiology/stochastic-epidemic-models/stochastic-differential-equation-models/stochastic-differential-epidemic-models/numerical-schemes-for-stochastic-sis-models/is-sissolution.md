# Is SISSolution

A process `I` solves the stochastic SIS equation of Gray et al. with parameters
`K, β, b, γ, σ` and initial value `I₀`: it is adapted with continuous paths, starts at `I₀`
almost surely, stays in `(0, K)` almost surely, at every time `t` its diffusion integrand
`σ (K - I_u) I_u` is jointly measurable on `(0, t] × Ω` and an `L²(P ⊗ du)`-limit of
elementary predictable integrands (so the stochastic integral below is the genuine Itô
integral), and for every `t ≥ 0`, almost surely,
`I_t = I₀ + ∫_0^t (η I_s - (β / K) I_s^2) ds + ∫_0^t σ (K - I_s) I_s dW_s`
with `η = β - b - γ`, where the stochastic integral is the `L²` Itô integral.
Gray et al. take `K > 0`, `β > 0`, `γ > 0`, `b ≥ 0`, `σ > 0` and `I₀ ∈ (0, K)`; there the
solution exists, is unique and stays in `(0, K)` almost surely.
