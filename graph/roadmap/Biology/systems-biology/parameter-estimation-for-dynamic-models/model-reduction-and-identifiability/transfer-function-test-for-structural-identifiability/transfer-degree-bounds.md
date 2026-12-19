# Degree bounds for LTI transfer functions

For any natural numbers `n, m, k, p`, any `LTIStructure n m k p` (whose parameter domain `Θ` is
open by construction), and every `θ ∈ Θ`, each entry of `V = C(sI - A)⁻¹x₀` and of
`W = C(sI - A)⁻¹B`, in lowest terms, has denominator degree at most `n`; if the structure is
compartmental, each has numerator degree at most `n - 1` under natural-number subtraction (at
`n = 0` the transfers are zero, their numerators have `natDegree` zero, and `0 - 1 = 0`).

## Sources

- J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10; preprint arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (transfer-matrix definition and degree property).
