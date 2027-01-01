# Perfectly secret ciphers have zero semantic-security advantage

Let a symmetric cipher have key generation given by a probability mass function on keys, probabilistic encryption $E(k, m)$ (a probability mass function on ciphertexts for each key $k$ and message $m$) and arbitrary decryption; the key, ciphertext and message sets need not be finite. Suppose it is perfectly secret in the sense that all messages have the same ciphertext law: for all messages $m_0, m_1$, the law of $E(K, m_0)$ equals the law of $E(K, m_1)$, where $K$ is drawn by key generation and the law averages over $K$ and the randomness of encryption.

Consider an adversary whose coins are drawn according to a probability mass function and which, as a function of its coins, chooses a challenge pair $(m_0, m_1)$ and then, given a ciphertext, outputs a guess bit, making no encryption queries in either stage; its computation is otherwise unrestricted. Let $\mathrm{Adm}$ be any relation on messages such that the adversary chooses an $\mathrm{Adm}$-pair at every value of its coins of positive probability. In the one-time semantic-security experiment, a key $K$, the adversary's coins and a uniform bit $b$ are drawn independently, the adversary receives a sample of $E(K, m_b)$ and outputs a guess. Then the adversary's advantage $\bigl|\Pr[\text{guess} = b] - \tfrac12\bigr|$ is $0$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- With key generation, encryption and the adversary's coins modeled by probability mass functions, if the ciphertext laws of $m_0$ and $m_1$ are only known to coincide for $\mathrm{Adm}$-pairs (for instance pairs of equal length, for a cipher that reveals the length), the advantage of every such adversary is still $0$ ([zero one-time advantage from equal admissible ciphertext laws](../../security-games/generic-security-games/cpa-advantage-eq-zero-of-equal-admissibl.md)).

Equal ciphertext laws for the allowed pairs give zero advantage under either normalization: the difference in output probabilities and the deviation of the guessing probability from one half both vanish. This includes the case where only pairs of equal length are allowed (Boneh and Shoup, Example 2.9 and Theorem 2.10) (not read; unverified).

## Sources

- C. E. Shannon, "Communication Theory of Secrecy Systems", Bell System Technical Journal 28(4), 1949, §10, Theorem 6.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, January 2023, <https://toc.cryptobook.us/book.pdf>, Definition 2.1 and Theorem 2.1, §2.2.2 (Attack Game 2.1 and Example 2.9) and §2.2.5 (Attack Game 2.4 and Theorem 2.10).
