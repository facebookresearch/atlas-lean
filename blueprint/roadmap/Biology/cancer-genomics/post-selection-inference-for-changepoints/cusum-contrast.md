# Cusum Contrast

The CUSUM contrast `g_{(s,b,e)} ∈ ℝⁿ`, the vector with `g_{(s,b,e)} ⬝ᵥ y = cusum y s b e`
(`cusumContrast_dotProduct`): its coordinate at position `i` (numbered from `1`) is
`√(1 / (1 / (e - b) + 1 / (b + 1 - s)))` times `1 / (e - b)` if `b < i ≤ e`, `-1 / (b + 1 - s)`
if `s ≤ i ≤ b`, and `0` otherwise.
