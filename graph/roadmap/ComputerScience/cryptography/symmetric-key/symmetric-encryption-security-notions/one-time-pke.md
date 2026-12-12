# The one-time public-key view of a private-key scheme

For a private-key scheme `S`, the
public-key scheme whose public and secret keys are trivial, whose encryption of `m` draws a fresh
key `k ← Gen` and returns `Enc_k(m)`, as the challenger of Boneh and Shoup's one-time game does,
and whose decryption always fails.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.2.2, Attack Game 2.1.
