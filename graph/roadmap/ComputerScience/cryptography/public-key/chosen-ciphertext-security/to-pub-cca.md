# Public-key CCA adversary built from a KEM CCA adversary

Its coins are the coins `r` of
`A` and two independent uniform keys `k₀` and `k₁`; it submits `(ι k₀, ι k₁)` as its challenge
messages without querying its oracle, then runs `A` on the public key, the challenge ciphertext,
the candidate key `k₀` and the coins `r`, forwarding each decapsulation query to its decryption
oracle and decoding each answer `m` to the key `k` with `ι k = m`, or to `⊥` if there is none.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), Exercise 12.5(f), which states, for `ι` the identity, that the KEM of Exercise 11.9(e) is 1CCA secure when the scheme is, and gives no reduction.
