# Mutual exclusivity test statistic as a standardized likelihood ratio

**Mutual exclusivity test statistic as a standardized likelihood ratio** (Szczurek and
Beerenwinkel, equation (5)). For a data matrix `Y` with `m` rows and `n` genes, every row of
positive probability under both models,
`V(Y) = log (P(Y | θ) / P(Y | q)) / (√m σ) - (log m / 2) (4 - n)`, where `σ` is the standard
deviation of the pointwise log-likelihood ratios; the test evaluates it at the maximum
likelihood estimates `θ = (γ̂, δ̂, α̂, β̂)` and `q = q̂`.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Testing for mutual exclusivity", equation (5).
