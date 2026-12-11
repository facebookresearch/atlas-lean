# Polynomial hash

For a key `k` and a message `m = (a₁, …, a_v)` over a commutative ring,
`polyHash k m` is Boneh and Shoup's `H_poly(k, m)`, computed by Horner's rule: start from `1`
and replace `t` by `t * k + aᵢ` for `i = 1, …, v`. The empty message hashes to `1`, and in
general the value is `k ^ v + a₁ * k ^ (v - 1) + ⋯ + a_v` (`polyHash_eq_pow_add_sum`).
