# Signed excess of observed counts over the neutral prediction

`excessCount H C ρ ℓmin = Σ_{ℓ ≥ ℓmin} (H ℓ - C * (1 - ρ) ^ ℓ)`:
the signed excess of observed counts over the neutral prediction
`neutralHistogram C ρ ℓ = C * (1 - ρ) ^ ℓ`. This is a `tsum` over all lengths,
with summands `0` below `ℓmin` and value `0` when the series is not summable.
