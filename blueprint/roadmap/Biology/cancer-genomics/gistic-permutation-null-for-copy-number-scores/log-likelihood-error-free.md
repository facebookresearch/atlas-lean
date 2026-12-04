# Log-likelihood of the error-free model

**Log-likelihood of the error-free model** (Szczurek and Beerenwinkel, equation (3)). For
row counts `c` of a pattern of `n` genes, `α = β = 0`, coverage `γ > 0` and impurity
`δ ∈ (0, 1)`, the log-likelihood is
`c₀ log (1 - γ) + ∑_{k=1}^{n} cₖ (log γ + log (k / n) + (k - 1) log δ + (n - k) log (1 - δ))`.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Parameter estimation in the model without errors", equation (3).
