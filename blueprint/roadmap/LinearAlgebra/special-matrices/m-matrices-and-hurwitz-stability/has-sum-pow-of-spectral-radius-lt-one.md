# Neumann series under a spectral radius below one

If the real matrix `K` has spectral
radius `< 1`, the series `∑ n, Kⁿ` converges to `(1 - K)⁻¹`. The series is summable by
`summable_pow_apply_of_spectralRadius_map_lt_one`: by Gelfand's formula, for any `r` between the
spectral radius and `1`, the entries of `Kⁿ` are eventually at most `rⁿ` in absolute value. Its
partial sums `(1 - K)⁻¹ (1 - K ^ N)` then tend to `(1 - K)⁻¹`.
