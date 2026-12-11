# Dudley integral

Entropy-integral Dudley bound in normalized form. Let `n ≥ 1` and let `U`
be a set of sample-value vectors with `0 ∈ U ⊆ [-1, 1] ^ n`. For every cutoff
`a > 0`, the normalized empirical Rademacher complexity obeys
`rademacherComplexity U ≤ dudleyIntegralRHS a n U`, where the right-hand side
is `4 * a` plus `(12 / √n)` times the ordinary set integral of the proper
`√(log (empiricalCoveringNumber b.toNNReal U).toNat)` over `(a, 1 / 2]`, i.e.
`4 * a + ((12 / √n) * ∫ ...)`. The interval is empty, so the integral is zero,
for `a ≥ 1 / 2`; at `a = 1 / 2` the bound is `2`. No oriented integral from
`a` is used above the endpoint.
