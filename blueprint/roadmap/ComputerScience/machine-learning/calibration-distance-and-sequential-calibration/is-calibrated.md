# Is Calibrated

A measurable predictor `g` is perfectly calibrated for a law `D` of a feature and a binary
label `y ∈ {0, 1}` when the label's conditional mean given the prediction equals the prediction:
`E[y | g(x)] = g(x)` almost surely under `D`.
