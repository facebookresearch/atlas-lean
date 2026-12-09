# Success Prob

The formula `q(t) = ρ / (ρ + e^{r t} - 1)` with `ρ = 1 - d / b` and `r = b - d`. For
`0 ≤ d < b` and `t ≥ 0` it lies in `(0, 1]` and is the success probability of the negative
binomial law of the clone size in the seeding model (`IsClonalSeeding.measureReal_cloneSize`).
