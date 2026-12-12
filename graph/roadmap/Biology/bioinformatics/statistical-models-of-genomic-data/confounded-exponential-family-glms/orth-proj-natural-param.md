# Exact confounder elimination

If `Γᵀ Γ` is invertible (`Γ` has full column rank), the
projection `P_Γ^⊥ = I - P_Γ` onto the orthogonal complement of the column space of `Γ`, with
`P_Γ = Γ (Γᵀ Γ)⁻¹ Γᵀ` (`hatMatrix Γ`) and `P_Γ^⊥ = residualMatrix Γ`, removes the confounders
exactly: `P_Γ^⊥ θ = P_Γ^⊥ B x` for all `x` and `z`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1.
