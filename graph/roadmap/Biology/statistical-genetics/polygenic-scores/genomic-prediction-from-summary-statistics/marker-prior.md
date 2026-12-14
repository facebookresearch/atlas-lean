# Marker Prior

The BayesR prior of one marker effect given the effect variance `v`: the mixture
`∑ c, π c • N(0, γ c * v)` of centered Gaussians, with weights `π c` and variance multipliers
`γ c`; a component with `γ c * v = 0` is the point mass at `0`. Negative weights are read as `0`
(`ENNReal.ofReal`) and negative variances as `0` (`Real.toNNReal`).
