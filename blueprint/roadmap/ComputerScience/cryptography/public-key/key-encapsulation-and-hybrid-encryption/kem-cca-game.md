# CCA experiment for key encapsulation

A uniform bit selects the encapsulated key or a
uniform key; the adversary sees the public key, the encapsulation and that key, and has a
decapsulation oracle that answers `⊥` on the challenge encapsulation; the experiment outputs `1`
when the adversary guesses the bit.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), Exercise 12.5, the 1CCA attack game for a KEM, in the bit-guessing version of Section 2.2.5.1; the book admits no decryption query equal to the challenge encapsulation, which the oracle here answers with `⊥`.
