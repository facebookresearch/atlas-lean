# Deterministic symmetric ciphers are not CPA secure

Let a correct symmetric cipher on $n$-bit messages encrypt $0^n$ deterministically under every key (from some $n_0$ on). For every $n \ge n_0$ with $n > 0$, the adversary that makes the queries $(0^n, 1^n)$ and then $(0^n, 0^n)$ and outputs $0$ iff the two answers are equal guesses the challenge bit with probability $1$: its distinguishing advantage $|\Pr[b' = 1 \mid b = 1] - \Pr[b' = 1 \mid b = 0]|$ is $1$, and its CPA advantage, the guessing advantage, is $\tfrac12$, the largest possible. For $n = 0$ the two messages coincide. Likewise a correct cipher whose ciphertexts on $n$-bit messages have exactly $n$ bits (zero ciphertext expansion), and so number at most $2^n$, is not CPA secure.

## Proof sketch

Under bit $0$ both queries encrypt $0^n$ and give the same ciphertext. Under bit $1$ the first query encrypts $1^n$, which differs from $0^n$ as $n > 0$, and by correctness cannot share a ciphertext with $0^n$.

## Expansion

The zero-expansion case reduces to the first, by a step derived here from correctness and counting. Under a fixed key, correctness makes the sets of possible ciphertexts of distinct messages disjoint, as decryption tells them apart. With at most $2^n$ possible ciphertexts for the $2^n$ messages, each message then has exactly one possible ciphertext, so encryption under each key is a bijection from messages to ciphertexts, hence deterministic, and the adversary above guesses the challenge bit with probability $1$ for every $n > 0$. The step uses only the number of ciphertexts, not their lengths.

## Depends on

- [CPA indistinguishability experiment](../../security-games/generic-security-games/cpa-game.md)
- [Correctness of a private-key encryption scheme](../../security-games/generic-security-games/correct.md)
- [CPA advantage](../../security-games/generic-security-games/cpa-advantage.md)

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 5.3: Attack Game 5.2 (the advantage $\mathrm{CPAadv}[A, E] = |\Pr[W_0] - \Pr[W_1]|$), Equation (5.4) (it is twice the bit-guessing advantage), Example 5.1 (a deterministic cipher has $\mathrm{CPAadv}[A, E] = 1$ against the queries $(m, m')$ and $(m, m)$ for distinct messages $m, m'$, its adversary outputting the opposite bit), and Exercise 5.10(a) (a cipher whose encryption of every message has its exact length is not CPA secure), <https://toc.cryptobook.us/book.pdf>.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.
