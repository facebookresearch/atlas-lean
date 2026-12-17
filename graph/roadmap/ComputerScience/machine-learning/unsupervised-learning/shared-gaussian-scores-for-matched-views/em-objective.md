# The EM objective

Let `Σ = WWᵀ + diag(ψ)` and `A = WᵀΣ⁻¹` for the current
parameters. For a candidate with loadings `W'`, threshold `λ` and data `X`, this is the sum over
columns `j` of the expectation of the candidate's unpenalized `completeCriterion` at column `xⱼ`
when `z ∼ N(Axⱼ, I − AW)`, the current posterior of the score, minus `λ ∑ᵢₖ |W'ᵢₖ|` once for the
whole fit (equations 10–12). No labels enter either term. `emObjective_eq` gives its closed form.
