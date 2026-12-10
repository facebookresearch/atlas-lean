# Seed loss probability

For a set `H ⊆ ℝ²`, a real `A` and a function `f : ℝ² → ℝ`,
`seedLossProb H A f = (1/A) ∫_{x' ∈ H} ∫_{x ∈ Hᶜ} f(x - x') dx dx'`. When `A` is the area of `H`
and `f` is the density of the seed displacement, independent of the parent's position, which is
uniform on `H`, this is the probability that a seed lands outside `H` (Hafner and Meyer (2024),
Proposition 1). As conventions, `1/A = 0` when `A = 0`, so then `seedLossProb H A f = 0`, and
each integral is a Bochner integral, `0` when its integrand is not integrable.
