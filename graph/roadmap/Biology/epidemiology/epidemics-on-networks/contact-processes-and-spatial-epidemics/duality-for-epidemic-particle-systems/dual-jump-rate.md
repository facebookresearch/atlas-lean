# Dual Jump Rate

The jump rate `ξ → ξ'` of the dual process on `Ω_N^dual` from `ξ = (ℓ, b, r)`: the sum of
`cpFlipRate λ b x` over the sites `x` with `ξ' = (ℓ, flip b x, r)`, of `𝒟 b_x (1 - b_{x+1})`
over the bonds `(x, x + 1)` with `ξ' = (ℓ, move b x (x + 1), r)` and of `𝒟 b_{x+1} (1 - b_x)`
over the bonds with `ξ' = (ℓ, move b (x + 1) x, r)`, plus `(α + γ) b_1` if
`ξ' = (ℓ + 1, b with site 1 emptied, r)`, plus `(β + δ) b_N` if
`ξ' = (ℓ, b with site N emptied, r + 1)`.
