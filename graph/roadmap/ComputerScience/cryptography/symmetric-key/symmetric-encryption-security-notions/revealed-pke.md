# The nested cipher with all keys but one revealed, as a public-key scheme

For a private-key
scheme `S` whose ciphertexts are messages and an index `d`, the public key is the vector of all
keys but the `d`-th, and there is no secret key: key generation draws `t` independent keys `ks`
from `Gen` and publishes `reveal ks d`, which has `none` at `d`. Encryption of `m` under a public
key `pk` draws a fresh key `k ← Gen` and encrypts `m` with the nested cipher `nested S t` under
the keys of `pk`, with `k` wherever `pk` has `none`; decryption always fails.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.4; O. Goldreich, *Foundations of Cryptography, Vol. II: Basic Applications*, Cambridge University Press, 2004, Section 5.2.
