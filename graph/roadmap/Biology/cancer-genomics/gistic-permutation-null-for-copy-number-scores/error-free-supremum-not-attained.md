# The impurity supremum is not attained when every nonempty row is full

**The impurity supremum is not attained when every nonempty row is full** (Szczurek and
Beerenwinkel). Let `c` be the row counts of a pattern of `n ≥ 2` genes with at least one nonempty
row, every nonempty row consisting of ones only (`cₖ = 0` for `1 ≤ k < n`). Then the impurity
estimate is `δ̂ = 1`, outside the parameter range `[0, 1)`; the supremum of the error-free
likelihood over `γ ∈ [0, 1]`, `δ ∈ [0, 1)` is the likelihood at `(γ̂, 1)`; and every `(γ, δ)`
in the parameter range has a strictly smaller likelihood, so the supremum is not attained.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Parameter estimation in the model without errors" (the impurity range `δ ∈ [0, 1)`).
