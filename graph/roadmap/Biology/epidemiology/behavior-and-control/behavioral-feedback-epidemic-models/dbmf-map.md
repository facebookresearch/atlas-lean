# Degree-based mean-field map of the activity-driven SIS epidemic

For parameters `P` and
`x : ι → ℝ`, read as the infected fractions `x_d` of the classes, the next state has entries
`(1 - δ) x_d + (1 - x_d) ∑_t n m_t β [1 - (1 - π_{d,S} d̄) (1 - π_{t,X} t̄)] x_t`, where
`d̄ = deg d / (n - 1)`, with `n` and the degrees cast to `ℝ` and the convention `x / 0 = 0` (so
`d̄ = 0` when `n = 1`). The map is defined on all of `ℝ^ι`.

## Sources

- A. R. Hota, T. Sneh and K. Gupta, arXiv:2011.00445v2, Definition 4.3, equation (4.3), with activation probabilities constant in time.
