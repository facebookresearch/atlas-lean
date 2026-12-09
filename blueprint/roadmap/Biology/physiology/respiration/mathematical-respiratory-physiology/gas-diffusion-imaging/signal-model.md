# Signal Model

Signal quantities for identical cylindrical acinar airways with shared effective
longitudinal and transverse diffusion coefficients `D_L` and `D_T` and baseline signal `S₀`.
Angles are measured in radians from an airway's axis to the diffusion-sensitizing gradient.
For `α ∈ [0, π]`, the apparent diffusion coefficient is
`apparentDiffusion α = D_L * cos(α)^2 + D_T * sin(α)^2` and the orientation density is
`orientationDensity α = sin(α) / 2`; for `b ≥ 0` and `α ∈ [0, π]`, the single-airway signal is
`airwaySignal b α = S₀ * exp(-b * apparentDiffusion α)`; for `b ≥ 0`, the voxel signal is
`voxelSignal b = ∫ α in 0..π, orientationDensity α * airwaySignal b α`, which equals
`S₀ * ∫ α in 0..π, (sin(α) / 2) * exp(-b * (D_L * cos(α)^2 + D_T * sin(α)^2))`.
The mean diffusivity is `meanDiffusivity = D_L / 3 + 2 * D_T / 3` and the anisotropy is
`anisotropy = D_L - D_T`. The structure imposes no sign conditions on `D_L`, `D_T` or `S₀`.
