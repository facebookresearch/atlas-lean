# Perfect secrecy of the additive and variable-length one-time pads and of the substitution cipher

Each cipher below draws its key uniformly. A cipher is perfectly secret when, for every distribution of the message and every ciphertext of positive probability, the conditional distribution of the message given that ciphertext equals its prior distribution.

1. For every finite abelian group $G$, the [additive one-time pad](additive-otp.md) on $G$, which encrypts $m$ as $m + k$ and decrypts $c$ as $c - k$, is perfectly secret.
2. For every natural number $L$, the [variable-length one-time pad](variable-length-otp.md) with key length $L$, which encrypts a bit string of length at most $L$, the empty string included, by exclusive or with the matching prefix of an $L$-bit key, is perfectly secret if and only if $L = 0$.
3. For every finite alphabet $\Sigma$ with at least two letters and every $n \ge 2$, the [substitution cipher](substitution-cipher.md) on words of length $n$ over $\Sigma$, which applies a permutation of $\Sigma$ letterwise, is not perfectly secret.

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
