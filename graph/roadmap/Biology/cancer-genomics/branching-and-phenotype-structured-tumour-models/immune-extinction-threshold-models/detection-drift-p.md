# Backward-equation drift coefficient

For a constant shedding rate `f*`,
`detectionDriftP f* η σ x = 2 (f* - η x) / (σ² x²)`; Lean division by `0` gives `0` at `x = 0`
or `σ = 0`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 7, Eq. (11).
