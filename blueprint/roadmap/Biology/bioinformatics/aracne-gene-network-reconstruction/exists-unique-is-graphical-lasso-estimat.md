# Existence and uniqueness of the weighted graphical lasso estimate

For a penalty matrix
`P` with nonnegative entries and positive diagonal and a positive semidefinite `S`, there is exactly
one positive definite `Θ` maximizing `log det Θ - tr (S Θ) - ∑ᵢⱼ Pᵢⱼ |Θᵢⱼ|` over positive definite
matrices. This extends Theorem 1 of Banerjee, El Ghaoui and d'Aspremont, the case of a constant
penalty (`existsUnique_isGraphicalLassoEstimate_const`).
