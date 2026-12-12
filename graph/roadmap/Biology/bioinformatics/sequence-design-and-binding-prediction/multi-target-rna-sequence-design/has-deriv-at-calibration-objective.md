# Gradient of the calibration objective

When some valid design exists, along the coordinate
line `θ + t eₗ` the calibration objective has derivative `E⋆_ℓ − 𝔼(F_ℓ ∣ exp θ)` at `t = 0`: the
gradient `ExponentialFamily.hasDerivAt_logPartition_line` of the log-partition function is its mean.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to multidimensional Boltzmann sampling".
