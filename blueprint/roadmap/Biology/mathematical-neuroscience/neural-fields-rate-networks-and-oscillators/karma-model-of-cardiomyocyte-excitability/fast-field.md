# Fast Field

For natural exponent `M`, real current `I`, frozen real gate `n` and real voltage `E`,
`fastField M I n E = -E + 2 * (3/2 - n^M) * E^2 * (1 - E/4) + I`.
This is the dimensionless voltage field in (3.1) of Gonzalez Herrero et al. (2021), with
`E* = 3/2` and `δ = 1/4`. The polynomial itself does not require `n ≥ 0` or `M > 0`.
