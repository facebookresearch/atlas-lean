# The `t`-fold nested cipher

**The `t`-fold nested cipher** (Boneh and Shoup, §2.4). For a private-key scheme `S` whose
ciphertexts are messages, `nested S t` draws its keys `ks : Fin t → K` as `t` independent keys
from `Gen`, encrypts a message by encrypting it with `ks 0`, the result with `ks 1`, and so on up
to `ks (t - 1)`, so that `E_t((k₁, …, k_t), m) = E(k_t, ⋯ E(k₁, m))` with `kᵢ = ks (i - 1)` (for
`t = 0` it returns the message), and decrypts with the keys in the reverse order, failing (`⊥`) as
soon as one decryption fails.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.4.
