# Input Response

The `144 × 1440` input-response matrix for rates `θ = (θ₁, θ₂)`: its entry in row `r` and
column `j` is `κ(10*(r+1) - j)` when `j < 10*(r+1)` and `0` otherwise, where
`κ(s) = θ₁ / (θ₁ - θ₂) * (exp(-θ₂*s) - exp(-θ₁*s))`, with `x / 0 = 0`, so the matrix is zero
when `θ₁ = θ₂`. Input index `j` denotes `q_{j+1}`; row `r` is sampled at minute `10*(r+1)`.
