# KEM of a public-key encryption scheme

For a scheme `S` whose message space contains the
key space `K`, embedded by `ι`: encapsulation draws a uniform key `k` and outputs it with an
encryption of `ι k`; decapsulation decrypts and returns the key `k` with `ι k` the decrypted
message, and `⊥` when decryption fails or the message is not of that form.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), Exercise 11.9(e), for `ι` the identity: a scheme whose message space is the key space.
