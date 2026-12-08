# Generic local identifiability of the mutual exclusivity model

**Generic local identifiability of the mutual exclusivity model** (Szczurek and
Beerenwinkel, Proposition 1). For a pattern of `n ≥ 4` genes, at almost every parameter point
`θ = (γ, δ, α, β)` (`θ 0 = γ`, `θ 1 = δ`, `θ 2 = α`, `θ 3 = β`) of the open cube `(0, 1)⁴`, for
Lebesgue measure, the derivative at `θ` of the map `θ ↦ (p₀, …, pₙ)` sending the parameters to
the row-count likelihoods (`rowProbabilityMap`) is injective: the Jacobian matrix of partial
derivatives `∂pₖ/∂θⱼ` has full rank `4`. Since `pₖ` is the probability of every observed row with
`k` ones (`rowLikelihood_eq_rowCountLikelihood`), the four parameters are then locally
identifiable from the distribution of the data at generic parameter values. This is the form of
identifiability that the source's proof establishes, from the Jacobian's rows for
`k = 0, 1, n - 1, n`. The statement takes `n ≥ 4`: the `n + 1` row-count likelihoods satisfy the
linear relation `∑ₖ C(n, k) pₖ = 1` (`sum_choose_mul_rowCountLikelihood`), so the Jacobian has
rank at most `n`.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Results, Proposition 1, and Text S1, "Identifiability of the mutual exclusivity model".
