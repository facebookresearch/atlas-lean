# The KEM whose key is its public key

Key generation draws a uniform public key `pk` in
the finite nonempty type `K` and takes `pk` as the secret key; encapsulation under `pk` returns
the key `pk` with the empty encapsulation `()`; decapsulation returns the secret key.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Exercise 11.9 (p. 460), for the notion of a KEM; the book does not give this KEM.
