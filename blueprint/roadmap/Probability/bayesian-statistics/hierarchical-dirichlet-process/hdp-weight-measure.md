# Hdp Weight Measure

The law of the weights `Z = (Z₀, Z₁, …)` of one group of the **hierarchical Dirichlet
process** with level one concentration `α > 0` and level two concentration `β` (Feng–Paguyo 2025,
§1): `Z_n = W_n ∏_{k<n} (1 - W_k)` (`stickWeight W n`), where `V` has the GEM(α) law and, given
`V`, the proportions `W_n` are independent with laws `hdpBreakLaw β V n` (`hdpBreakKernel β`).
For `β > 0` these laws are almost surely `Beta(β V_n, β (1 - ∑_{k ≤ n} V_k))`
(`ae_hdpBreakLaw_eq_betaMeasure`); for `β ≤ 0` the law of the weights is the Dirac mass at the
zero sequence (`hdpWeightMeasure_of_nonpos`). Indices start at `0`.
