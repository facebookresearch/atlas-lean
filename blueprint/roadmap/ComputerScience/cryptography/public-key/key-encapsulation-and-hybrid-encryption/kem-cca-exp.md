# KEM CCA experiment with a fixed challenge bit

The CPA experiment `kemExp` with
challenge bit `b`, in which the adversary's guess is run against the decapsulation oracle for the
challenge encapsulation.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), Exercise 12.5: Experiment `b` of the 1CCA attack game for a KEM, with `false` for `0` (the encapsulated key) and `true` for `1` (a uniform key); the book admits no decryption query equal to the challenge encapsulation, which the oracle here answers with `⊥`.
