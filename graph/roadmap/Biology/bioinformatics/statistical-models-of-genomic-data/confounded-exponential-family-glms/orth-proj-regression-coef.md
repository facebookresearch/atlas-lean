# The projected regression coefficient is the projected direct effect

If the entries of
`x xᵀ` and of `z xᵀ` are integrable, `E[x xᵀ]` is invertible and `Γᵀ Γ` is invertible, then
`θ = B x + Γ z` satisfies `P_Γ^⊥ E[θ xᵀ] E[x xᵀ]⁻¹ = P_Γ^⊥ B` with `P_Γ^⊥ = I - P_Γ`
(`residualMatrix Γ`): the part of `B` orthogonal to the column space of `Γ` is determined by the
second moments of `(x, θ)` and by `P_Γ`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1.
