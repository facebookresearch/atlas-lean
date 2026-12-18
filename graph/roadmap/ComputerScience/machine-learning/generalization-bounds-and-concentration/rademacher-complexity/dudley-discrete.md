# Dudley discrete

Discrete Dudley chaining bound in normalized form. Let `n ≥ 1`, let `U`
be a set of sample-value vectors with `0 ∈ U ⊆ [-1, 1] ^ n` (possibly
infinite), and for every integer truncation index `N ≥ 1`, the normalized
empirical Rademacher complexity obeys
`rademacherComplexity U ≤ dudleyDiscreteRHS N n U`, where the right-hand side
is the dyadic truncated sum with residual `2 / 2 ^ N`, coefficient `6 / √n`,
scales `2 ^ -i` for `1 ≤ i ≤ N - 1`, and proper internal
`empiricalCoveringNumber` values at Euclidean radii `2 ^ -i * √n`. For `N = 1`
the sum is empty and the right-hand side is one.
