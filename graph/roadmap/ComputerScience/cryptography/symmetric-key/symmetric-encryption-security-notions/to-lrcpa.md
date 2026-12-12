# The left-or-right reduction of a repeated-ciphertext adversary

**The left-or-right reduction of a repeated-ciphertext adversary**, a reduction for Boneh and
Shoup's Exercise 5.12: for an adversary `A` and a number `q`, the multi-challenge left-or-right CPA
adversary whose coins are the coins `r` of `A` together with `ρ : ℕ → M`, where
`ρ 0, …, ρ (q - 1)` are independent uniform messages and `ρ j` is the default message for `j ≥ q`.
It runs `A` on `r`, answers the query of `A` number `j` (counting from `0`), a message `m`, by the
left-or-right query `(m, ρ j)`, and outputs `1` (`true`) iff the ciphertexts it receives are
pairwise distinct, so `0` iff two of them are equal.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Exercise 5.12 (the repeated-ciphertext game).
