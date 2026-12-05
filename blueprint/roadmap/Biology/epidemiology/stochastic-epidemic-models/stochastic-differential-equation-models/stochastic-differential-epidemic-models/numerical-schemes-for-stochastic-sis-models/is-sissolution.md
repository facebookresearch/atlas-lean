# Is SISSolution

A process `I` solves the stochastic SIS equation of Gray et al. with parameters
`K, β, b, γ, σ` and initial value `I₀`: it is adapted with continuous paths, starts at `I₀`,
stays in `(0, K)` almost surely, its diffusion integrand is Itô-approximable at every time
(so the stochastic integral below is the genuine Itô integral), and it satisfies
`I_t = I₀ + ∫_0^t (η I_s - (β / K) I_s^2) ds + ∫_0^t σ (K - I_s) I_s dW_s`
with `η = β - b - γ`, where the stochastic integral is the repository's `L²` Itô integral
`ProbabilityTheory.itoIntegral`.
