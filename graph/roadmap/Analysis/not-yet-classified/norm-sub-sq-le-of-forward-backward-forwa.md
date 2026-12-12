# Forward Backward Forward Step

Tseng's forward-backward-forward estimate: for a pseudomonotone `L`-Lipschitz `F`, step size
`λ > 0`, a solution `x⋆` of the variational inequality on `C`, `y` the projection of `x - λ F x`
onto `C` (given by its variational characterization) and `x⁺ = y + λ (F x - F y)`,
`‖x⁺ - x⋆‖² ≤ ‖x - x⋆‖² - (1 - λ² L²) ‖y - x‖²`.
