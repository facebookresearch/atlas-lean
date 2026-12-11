# The message-recovery experiment

**The message-recovery experiment** (Boneh and Shoup, Attack Game 2.2) of a private-key
scheme `S` on a finite nonempty message type `M` with decidable equality: draw a uniform message
`m`, a key `k ← Gen`, a ciphertext `c ← Enc_k(m)` and the adversary's coins `r`, and output `1`
exactly when the adversary's guess `A.guess c r` is `m`.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.2.3.1, Attack Game 2.2.
