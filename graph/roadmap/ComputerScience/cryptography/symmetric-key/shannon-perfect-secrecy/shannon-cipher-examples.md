# Perfect secrecy of the additive and variable-length one-time pads and of the substitution cipher

Each cipher draws its key $k$ uniformly. It is [perfectly secure](perfect-security-characterizations.md) exactly when the ciphertext distribution is the same for every message.

1. On any finite abelian group, the [additive one-time pad](additive-otp.md) encrypts a message $m$ as $m+k$ and decrypts a ciphertext $c$ as $c-k$. It is perfectly secure.
2. For a natural number $L$, the [variable-length one-time pad](variable-length-otp.md) encrypts any bit string of length at most $L$, including the empty string, by XOR with the matching prefix of an $L$-bit key. It is perfectly secure if and only if $L=0$.
3. Let $\Sigma$ be a finite alphabet with decidable equality and at least two symbols. For each word length $n\ge 2$, the [substitution cipher](substitution-cipher.md) is not perfectly secure. Its key is a uniformly random permutation of $\Sigma$, applied to every letter of the word.

## Proof sketch

For fixed $m$, the map $k\mapsto m+k$ is a bijection, so the additive pad gives a uniform ciphertext. The variable-length pad preserves length, so for $L>0$ the ciphertext distinguishes the empty message from a one-bit message. For $L=0$ there is only one message. Finally, a permutation preserves both equality and inequality: the first two ciphertext letters always agree for a word starting with $aa$ and never agree for one starting with $ab$ when $a\ne b$.

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
