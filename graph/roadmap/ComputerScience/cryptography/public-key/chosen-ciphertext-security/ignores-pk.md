# A KEM adversary that ignores the public key

Its guess is the same function of the
encapsulation, the candidate key and its coins for every public key.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Exercise 11.9 (p. 460): in its semantic-security game for KEMs, the challenger sends the adversary the key `k_b` and the encapsulation `c_kem`, and not the public key.
