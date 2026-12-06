# Repeated-ciphertext game

**Repeated-ciphertext game** (Boneh and Shoup, Exercise 5.12): a key `k ← Gen` and the
adversary's coins are drawn, the adversary runs with the oracle `Enc_k`, which answers every query
`m` with a fresh encryption of `m`, and the game outputs `1` (`true`) when two of the answers are
equal ciphertexts.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Exercise 5.12.
