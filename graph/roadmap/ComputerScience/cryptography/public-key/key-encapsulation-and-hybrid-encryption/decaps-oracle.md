# Decapsulation oracle of the KEM CCA experiment

With secret key `sk`, it answers a query
`e` with the decapsulation of `e`, and with `⊥` when `e` is the challenge encapsulation `ch`.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), Exercise 12.5, whose challenger answers each decryption query `ĉ` with `Dkem(sk, ĉ)` and admits no query equal to the challenge encapsulation; here that query is answered with `⊥` instead, as `pubDecOracle` answers the challenge ciphertext.
