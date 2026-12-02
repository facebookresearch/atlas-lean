# Probability that a zero-truncated Poisson count is at least two

If `N` is Poisson with
mean `r > 0`, then `Pr(N ≥ 2 | N ≥ 1) = 1 - r / (e^r - 1)`. Here `r` is a nonnegative real, and
`Po(r)[|Ici 1]` is the Poisson law conditioned on `N ≥ 1`, the zero-truncated Poisson law.

In droplet single-cell sequencing this is the multiplet frequency under Poisson loading of cells
into droplets, which J. D. Bloom, PeerJ 6 (2018), e5578, Results, Eq. (3), derives for two cell
types loaded with means `μ₁` and `μ₂`, `r = μ₁ + μ₂` (the exponent published there as
`−μ₁ + μ₂` stands for `−(μ₁ + μ₂)`).
