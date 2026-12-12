# Vector Field

The multi-resource chemostat vector field at the state `z = (u, R)` of consumer densities
`u : Fin n → ℝ` and resource concentrations `R : Fin r → ℝ`: its consumer components are
`uᵢ (-d(xᵢ) + ∑_k η_k(xᵢ) R_k)` and its resource components are
`g_k - R_k (1 + ∑_j η_k(xⱼ) uⱼ)`.
