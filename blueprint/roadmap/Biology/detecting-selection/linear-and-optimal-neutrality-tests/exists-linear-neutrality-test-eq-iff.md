# The centred, unit-variance linear statistics of the spectrum are the nondegenerate tests

(Ramos-Onsins et al. 2023, Section 2.1). Let each `ξ i` be integrable with the neutral mean
`E_μ ξ_i = θ L / i` for `1 ≤ i ≤ n - 1`, where `θ L ≠ 0`. A linear statistic
`∑_{i=1}^{n-1} a_i ξ_i` is a test `T_W` with weights summing to `0` (and a numerator of nonzero
variance) exactly when it has mean `0` and variance `1` under `μ`; one may then take
`W_i = a_i / i`, and any positive multiple gives the same test (`linearNeutralityTest_const_mul`).
