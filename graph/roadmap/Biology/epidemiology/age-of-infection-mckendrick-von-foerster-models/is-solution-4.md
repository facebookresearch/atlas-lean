# Threshold-delay COVID-19 model: solutions

`(S, A, I)` solves the threshold-delay model
with history `(S, A, I)` on `(-∞, 0]`: the three functions are continuous on `ℝ`, and at every
`t ≥ 0` their right derivatives are, with the latency period `σ(t) = τ(A(t) + I(t))`,
`S'(t) = π_S - α S(t) (A(t) + I(t)) / N - d_S S(t)`,
`A'(t) = α e^{-η σ(t)} S(t - σ(t)) (A(t - σ(t)) + I(t - σ(t))) / N - (δ + d_S) A(t)` and
`I'(t) = δ₁ A(t) - (μ + d + d_S) I(t)`. Here `I` is the unreported symptomatic class `I_u`.

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer (2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, system (1.27), with the factor `1 / N` of its equilibrium equations in the equation for `A`).
