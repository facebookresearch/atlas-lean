# The semantic-security adversary built from a message-recovery adversary

**The semantic-security adversary built from a message-recovery adversary** (Boneh and
Shoup, proof of Theorem 2.7), on a finite nonempty message type with decidable equality. Its
coins are two independent uniform messages `m₀`, `m₁` and coins `r` of `A`. It submits the
challenge pair `(m₀, m₁)` without querying its encryption oracle, runs `A` once on the challenge
ciphertext `c` with the coins `r`, and outputs `1` exactly when `A.guess c r = m₁`. Besides that
run of `A`, it only samples two uniform messages and compares two messages.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.2.3.1, proof of Theorem 2.7.
