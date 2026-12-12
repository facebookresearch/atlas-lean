# The re-encryption adversary

**The re-encryption adversary** against a private-key encryption scheme. It challenges with
the pair `(m₀, m₁)`, asks its encryption oracle for an encryption of `m₀`, and guesses `true`
(the bit `1`) exactly when this answer differs from the challenge ciphertext, so it outputs `0`
iff the two ciphertexts are equal. It uses no coins. In Boneh and Shoup's left-or-right
experiment its two queries are `(m₀, m₁)` and `(m₀, m₀)`, those of their Example 5.1, whose
adversary outputs the opposite bit.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Section 5.3, Example 5.1.
