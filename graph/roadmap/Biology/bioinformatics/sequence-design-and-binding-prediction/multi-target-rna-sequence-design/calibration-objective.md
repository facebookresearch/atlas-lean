# Calibration objective

In the log-weights `θ_ℓ = ln π_ℓ`, the function
`Φ(θ) = ln Z_{exp θ} + ∑_ℓ θ_ℓ E⋆_ℓ` of the targets `E⋆`, an exponential-family log-partition
function plus a linear term (`calibrationObjective_eq_logPartition`); it is convex
(`convexOn_calibrationObjective`), and its minimizers are exactly the log-weights with
`𝔼(F_ℓ ∣ π) = E⋆_ℓ` for every `ℓ` (`expectedFeature_eq_iff_isMinOn`).

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to multidimensional Boltzmann sampling" (restatement as a convex optimization problem).
