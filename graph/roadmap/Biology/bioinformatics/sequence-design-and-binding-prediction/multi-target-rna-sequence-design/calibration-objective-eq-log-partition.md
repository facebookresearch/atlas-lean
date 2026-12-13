# The calibration objective is an exponential-family log-partition function

In the
log-weights `θ`, `Φ(θ)` is the log-partition function `ExponentialFamily.logPartition h T θ` of
`CSLibExt/MachineLearning/Discriminative/ExponentialFamily.lean` on the sequences, with base measure
`h` equal to `1` on the valid designs and `0` elsewhere and sufficient statistic `T(S) = −F(S)`,
plus `θ ⬝ᵥ E⋆`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to multidimensional Boltzmann sampling" (restatement as a convex optimization problem).
