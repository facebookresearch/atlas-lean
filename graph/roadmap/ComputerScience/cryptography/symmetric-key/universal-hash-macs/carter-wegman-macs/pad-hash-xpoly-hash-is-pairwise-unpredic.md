# The padded `H_xpoly` is pairwise unpredictable

**The padded `H_xpoly` is pairwise unpredictable** (Boneh and Shoup, equation (7.33)). For a
prime `p` and a length bound `ℓ`, the hash with key `(k₁, k₂)` in `ZMod p × ZMod p` that sends a
message `(a₁, …, a_v)` of length at most `ℓ` to `k₁ ^ (v + 1) + a₁ * k₁ ^ v + ⋯ + a_v * k₁ + k₂`
is an `(ℓ + 1) / p`-PUF.
