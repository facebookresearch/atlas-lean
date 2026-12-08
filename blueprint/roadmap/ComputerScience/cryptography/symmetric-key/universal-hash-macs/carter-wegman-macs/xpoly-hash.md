# The hash `H_xpoly`

**The hash `H_xpoly`** (Boneh and Shoup, equation (7.23)). For a key `k` and a message
`m = (a₁, …, a_v)` over a commutative ring, `xpolyHash k m` is `k * polyHash k m`, the key times
the polynomial hash. Its value is `k ^ (v + 1) + a₁ * k ^ v + ⋯ + a_v * k`
(`xpolyHash_eq_pow_add_sum`); the empty message hashes to `k`.
