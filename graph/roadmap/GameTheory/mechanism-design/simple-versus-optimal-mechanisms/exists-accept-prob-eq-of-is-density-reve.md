# The highest price with a given acceptance probability

For ordered endpoints
`a i < b i`, a continuous positive density `f i` of total mass one on `[a i, b i]` and
`q ∈ (0, 1]`, there is a price `v` accepted with probability `q` such that every strictly
higher price is accepted with probability below `q`, and every revenue curve `R` of `f i`
(`IsDensityRevenueCurve`) satisfies `R q = v * q`. Lower prices may also be accepted with
probability `q`: for the uniform law on `[1, 2]` and `q = 1`, the prices `0` and `1` are both
accepted with probability `1`.
