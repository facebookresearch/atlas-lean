# Selection Row

The rows of the matrix `Γ` of the selection event of the locations `b` and directions `d`.
With `g_ℓ = stepContrast n b ℓ (b ℓ)` the winning contrast of the step of index `ℓ`, that step
contributes the sign row `d_ℓ g_ℓ` (index `⟨ℓ, none⟩`) and, for each competitor `c`, the two rows
`d_ℓ g_ℓ - g_c` and `d_ℓ g_ℓ + g_c` (indices `⟨ℓ, some (c, true)⟩` and `⟨ℓ, some (c, false)⟩`),
where `g_c = stepContrast n b ℓ c`: the rows of `d_ℓ g_ℓᵀ y ≥ 0` and
`d_ℓ g_ℓᵀ y ≥ |g_cᵀ y|`.
