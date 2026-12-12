# The shared score of an observation

For a stacked observation `x` at fixed
parameters, the score is `Ax`, where `Σ = WWᵀ + diag(ψ)` and `A = WᵀΣ⁻¹`. Positive noise variances
make `Σ` invertible. Using estimates for `W` and `ψ` gives a plug-in score; this map does not fit
parameters or labels.
