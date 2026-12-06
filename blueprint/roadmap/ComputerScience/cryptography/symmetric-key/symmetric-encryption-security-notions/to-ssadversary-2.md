# The one-time semantic-security adversary built from a nested-encryption adversary

**The one-time semantic-security adversary built from a nested-encryption adversary**, the
elementary wrapper `B` of Boneh and Shoup's Theorem 2.12, whose proof they leave to Exercise 2.15
(two layers), for a scheme with explicit encryption randomness `Enc_k(m) = encR k m ω`, `ω ← ρ`,
and keys drawn from `gen`. Its coins are coins `r` of `A`, `t` independent keys `ks` drawn from
`gen` and `t` independent randomness values `ωs` drawn from `ρ`. With `((m₀, m₁), d) = A.choose r`,
it submits, without querying its encryption oracle, the pair obtained by applying the layers
`0, …, d - 1` to `m₀` and to `m₁` with the keys `ks` and the randomness `ωs`; on the challenge
ciphertext `c` it applies the layers `d + 1, …, t - 1` and outputs `A`'s bit on the result and on
all keys but the `d`-th (`reveal ks d`).

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.4 (Theorem 2.12) and Exercise 2.15.
