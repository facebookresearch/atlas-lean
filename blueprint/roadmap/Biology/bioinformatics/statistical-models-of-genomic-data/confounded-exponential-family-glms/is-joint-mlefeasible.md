# Feasible set of the joint maximum likelihood problem

For the design `X`, a triple
`(F, W, Γ)` with `F ∈ ℝ^(p×d)`, `W ∈ ℝ^(n×r)` and `Γ ∈ ℝ^(p×r)` is feasible when every entry of
`X Fᵀ + W Γᵀ` lies in `R_C` (`boundedDomain`) and `P_X W = 0`, where `P_X = X (Xᵀ X)⁻¹ Xᵀ`
(`hatMatrix`). When `Xᵀ X` is singular, `P_X = 0` and the second condition is vacuous.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3, problem (3.4).
