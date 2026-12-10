# The fitted score matrix

For a stacked data matrix `X` with `n` columns, the
fitted score matrix is `M = AX`, where `A = WᵀΣ⁻¹` and `Σ = WWᵀ + diag(ψ)`. Fitted parameter values
may be substituted here; the multiplication does not estimate them.
