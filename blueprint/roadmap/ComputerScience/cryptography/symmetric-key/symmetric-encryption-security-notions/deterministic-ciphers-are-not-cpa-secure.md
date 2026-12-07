# Deterministic symmetric ciphers are not CPA secure

For every $n$, let $S_n$ be a private-key encryption scheme on the $n$-bit messages, with ciphertexts of decidable equality, and let $S_n$ be correct for every $n \ge n_0$. Let $A_n$ be the re-encryption adversary: it challenges with $(0^n, 1^n)$, then asks its encryption oracle for an encryption of $0^n$, and outputs $0$ iff the two ciphertexts are equal.

1. If for every $n \ge n_0$ the encryption of $0^n$ is a point mass under every key in the support of key generation, then for every $n \ge n_0$ with $n > 0$ the adversary $A_n$ wins the CPA indistinguishability experiment with probability $1$, and its distinguishing advantage $|\Pr[b' = 1 \mid b = 1] - \Pr[b' = 1 \mid b = 0]|$ between the experiment's two worlds is $1$.
2. If for every $n \ge n_0$ the ciphertexts of $S_n$ form a finite set with at most $2^n$ elements, the number of messages (zero ciphertext expansion), then the CPA advantage, the guessing advantage, of the adversary family $(A_n)$ is not negligible.

## Proof sketch

For 1: under bit $0$ the challenge and the oracle's answer both encrypt $0^n$ and give the same ciphertext. Under bit $1$ the challenge encrypts $1^n$, which differs from $0^n$ as $n > 0$, and by correctness cannot share a ciphertext with the encryption of $0^n$. For 2: by the counting step below, the encryption of every message, $0^n$ included, is then a point mass under every key in the support of key generation for $n \ge n_0$, so by 1 and the first step below the guessing advantage of $A_n$ is $\tfrac12$ for every $n \ge \max(n_0, 1)$, a positive constant, which is not negligible.

## Expansion

Two steps are derived here. First, an adversary that wins the CPA indistinguishability experiment with probability $1$ has guessing advantage $|1 - \tfrac12| = \tfrac12$, half its distinguishing advantage, as Boneh and Shoup's Equation (5.4) relates the two; this is the largest possible. Second, the counting step: under a fixed key in the support of key generation, correctness of $S_n$ for $n \ge n_0$ makes the sets of possible ciphertexts of distinct messages disjoint, as decryption tells them apart. With at most $2^n$ possible ciphertexts for the $2^n$ messages, each message then has exactly one possible ciphertext, so encryption under that key is a bijection from messages to ciphertexts, hence deterministic. The step uses only the number of ciphertexts, not their lengths.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 5.3: Attack Game 5.2 (the advantage $\mathrm{CPAadv}[A, E] = |\Pr[W_0] - \Pr[W_1]|$), Equation (5.4) (it is twice the bit-guessing advantage), Example 5.1 (a deterministic cipher has $\mathrm{CPAadv}[A, E] = 1$ against the queries $(m, m')$ and $(m, m)$ for distinct messages $m, m'$, its adversary outputting the opposite bit), and Exercise 5.10(a) (a cipher whose encryption of every message has its exact length is not CPA secure), <https://toc.cryptobook.us/book.pdf>.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.
