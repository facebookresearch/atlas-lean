# Adaptive single-challenge chosen-ciphertext security of public-key encryption

The predicate: every uniform probabilistic
polynomial-time two-stage adversary has negligible guessing advantage in `pubCcaGame`.
The adversary sees the public key, may decrypt before the challenge, chooses one pair
of equal-length messages, receives an encryption of the message selected by a uniform
bit, may decrypt afterward except for the challenge ciphertext, and guesses the bit.
The numeral 1 counts challenges, not decryption queries.

This is the fixed-length instance of the definition: at parameter `n`, messages are
`Fin (length.eval n) → Bool`. Keys and ciphertexts are bitstrings; `_hsize` records the
polynomial output-length bounds supplied by polynomial-time key generation and
encryption. Correctness and efficiency of the scheme itself are separate properties.

Efficiency is represented by uniform polynomial-time transcript-processing functions
(`IsPolyTime`), polynomially many uniform random bits, polynomial query lengths, and
polynomially many queries in each stage. Oracle answers have polynomial length because
messages do. The security parameter is unary. This is the standard transcript model
of a PPT oracle algorithm; it restricts local computation as well as query counts.
It does not substitute `PolyQueryBounded` or an arbitrary admissibility predicate for PPT.

Non-adaptive CCA restricts the second stage to no decryption queries. Batch CCA uses
several challenge pairs with a common bit and excludes every challenge ciphertext;
those are distinct experiments from the single-challenge definition specified here.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, chosen-ciphertext security of public-key encryption; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, third edition, CRC Press, 2020, chosen-ciphertext security of public-key encryption.
