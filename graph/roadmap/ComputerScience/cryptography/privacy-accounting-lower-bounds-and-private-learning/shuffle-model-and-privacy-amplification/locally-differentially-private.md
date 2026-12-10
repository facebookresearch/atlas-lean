# Locally Differentially Private

A randomizer `R` is `ε₀`-locally differentially private if, for all inputs `x, x'` and all
measurable events `E ⊆ Y`, `Pr[R(x) ∈ E] ≤ exp(ε₀) Pr[R(x') ∈ E]`. The `PMF` supplies
probability normalization.
