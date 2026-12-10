# Degree bounds for LTI transfer functions

Let `n, k, p > 0`, let `Θ` be nonempty and
`τ > 0`. For every `θ ∈ Θ`, each entry of `V = C(sI - A)⁻¹x₀` and of `W = C(sI - A)⁻¹B`, in
lowest terms, has denominator degree at most `n`; if the structure is compartmental, each has
numerator degree at most `n - 1`. The hypotheses are those of the whole test: positive state,
output and parameter dimensions, a nonempty open parameter domain, a positive observation
horizon `τ`, and, when there are no inputs, an initial state that is not an equilibrium
(`A(θ) x₀(θ) ≠ 0`) for almost every parameter.

## Sources

- J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10; preprint arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (transfer-matrix definition and degree property).
