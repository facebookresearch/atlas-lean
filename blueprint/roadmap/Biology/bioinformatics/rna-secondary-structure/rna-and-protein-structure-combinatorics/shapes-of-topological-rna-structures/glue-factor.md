# Glue Factor

One gluing factor of `a^(g)_t`, at source index `i = j + 1`:
`(2 * g_i)⁻¹ * C(2g + t - (2 * g_{i-1} + (i - 1)) + t_i, 2 * (g_i - g_{i-1}) + 1)`.
The binomial top is evaluated in `ℤ` (it is nonnegative on valid data) and
truncated with `Int.toNat`; the bottom uses exact `ℕ` subtraction since
`g_i > g_{i-1}` on valid data.
