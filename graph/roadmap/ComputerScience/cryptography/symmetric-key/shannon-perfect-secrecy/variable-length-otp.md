# The variable-length one-time pad

Let $L$ be a natural number. The variable-length
one-time pad with key length $L$ is the private-key encryption scheme whose messages and
ciphertexts are the bit strings of length at most $L$, the empty string included, and whose keys
are the bit strings of length $L$, the key being drawn uniformly. It encrypts a message $m$ of
length $\ell$ as the bitwise exclusive or of the first $\ell$ bits of the key with $m$, and it
decrypts a ciphertext $c$ of length $\ell$ as the bitwise exclusive or of the first $\ell$ bits of
the key with $c$.

## Sources

- Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Section 2.1, Example 2.2; the key is drawn uniformly as in Definition 2.1.
