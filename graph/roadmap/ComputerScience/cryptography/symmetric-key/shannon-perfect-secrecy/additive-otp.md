# The additive one-time pad

Let $G$ be a finite abelian group, written additively. The
additive one-time pad on $G$ is the private-key encryption scheme with messages, keys and
ciphertexts in $G$ whose key $k$ is drawn uniformly from $G$, which encrypts a message $m$ as
$m + k$, and which decrypts a ciphertext $c$ as $c - k$.

## Sources

- Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Section 2.1, Example 2.4, which defines the additive one-time pad only on $\{0, \dots, n - 1\}$ with addition modulo $n$; the key is drawn uniformly as in Definition 2.1.
