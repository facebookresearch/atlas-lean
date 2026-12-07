# Generalized Singleton bound for list decoding

A finite code over a nonempty alphabet
of size `q`, list decodable from `e` errors with list size `L ≥ 1`, satisfies
`|C| ≤ L * q^(n - a)` for `a = ⌊(L + 1)e/L⌋ ≤ n`. For a linear code over a field of size
`q > L`, its dimension is at most `n - a`. The condition `q > L` is essential: the full binary
length-one code with `L = 2` and `e = a = 1` has dimension one.

For `e = ⌊ρn⌋`, `ρ ≥ 0`, positive length, nonempty code and `q ≥ 2`, the rate
`R = log_q |C| / n` satisfies the explicit finite-length bound
`ρ ≤ L/(L + 1) * (1 - R) + (L/(L + 1) * (log_q L + 1) + 1)/n`.
For fixed `q` and `L`, the final term tends to zero, giving the asymptotic bound.
The case `L = 1` recovers the Singleton bound.

## Sources

- Chong Shangguan and Itzhak Tamo, "Combinatorial list-decoding of Reed-Solomon codes beyond the Johnson radius", STOC 2020, arXiv:1911.01502, Theorem 1.2.
