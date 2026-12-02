# Uniqueness of the graphical lasso estimate

For a penalty matrix `P` with nonnegative
entries and any `S`, there is at most one estimate, as the objective is strictly concave on
positive definite matrices. This extends the uniqueness half of Theorem 1 of Banerjee, El Ghaoui
and d'Aspremont (constant penalty `ρ > 0`) to nonnegative weights, so it also covers an unpenalized
diagonal, zero weights and `ρ = 0`, where `existsUnique_isGraphicalLassoEstimate` does not
apply.
