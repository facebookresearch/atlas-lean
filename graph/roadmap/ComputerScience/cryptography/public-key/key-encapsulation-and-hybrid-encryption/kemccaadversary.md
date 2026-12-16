# Chosen-ciphertext adversary against a KEM

From the public key, the challenge
encapsulation and a candidate key, it runs an oracle algorithm with decapsulation queries (a
query `e` is answered in `Option K`, with `none` for `⊥`) and guesses whether the key is random.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), Exercise 12.5: the adversary of the 1CCA attack game for a KEM, which is sent a key and the challenge encapsulation, makes decryption queries and outputs a bit.
