# Gibbs inequality

**Gibbs inequality** (first-order convexity of the calibration objective). When some valid
design exists, for all log-weights `θ` and `μ`,
`Φ(μ) ≥ Φ(θ) + ∑_ℓ (μ_ℓ − θ_ℓ) (E⋆_ℓ − 𝔼(F_ℓ ∣ exp θ))`: the supporting-hyperplane inequality
`ExponentialFamily.logPartition_sub_ge` through `calibrationObjective_eq_logPartition`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to multidimensional Boltzmann sampling".
