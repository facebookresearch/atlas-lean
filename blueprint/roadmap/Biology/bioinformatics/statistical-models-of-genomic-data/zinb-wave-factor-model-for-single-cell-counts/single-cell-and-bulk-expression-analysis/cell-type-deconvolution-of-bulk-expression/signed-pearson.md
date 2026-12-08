# Signed Pearson?

The signed Pearson correlation of finite profiles `x` and `y`: with
`u = x − mean x` and `v = y − mean y`, return `some ((u ⬝ᵥ v) / √((u ⬝ᵥ u) * (v ⬝ᵥ v)))`
when both profiles are nonconstant, and `none` otherwise.
