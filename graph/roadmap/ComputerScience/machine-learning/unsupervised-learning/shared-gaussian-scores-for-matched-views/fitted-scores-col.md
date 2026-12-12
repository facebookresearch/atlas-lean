# Columns of the fitted score matrix

Column `j` of the fitted matrix `M = AX`
is `A X[:,j]`, the score of column `j` using all its features. Here `A = Wᵀ(WWᵀ + diag(ψ))⁻¹` uses
the same model parameters for each observation.
