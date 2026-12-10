# Coefficient matrix of the truncated equilibrium equations

The `j × j` matrix `M` (zero-based indices) with `M 0 0 = a.selfLimitation`,
`M i (i + 1) = a.attack i`, `M (i + 1) i = -a.efficiency (i + 1)` and all other entries `0`;
coefficients with index `≥ n` are read as `0`. Its rows are the linear parts of the
equilibrium equations of the first `j` species, with their signs reversed.
