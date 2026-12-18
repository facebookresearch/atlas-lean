# Perfectly secret ciphers have zero semantic-security advantage

Let a symmetric cipher have key generation given by an arbitrary probability distribution on keys, probabilistic encryption $E(k, m)$ (a probability distribution on ciphertexts for each key $k$ and message $m$) and arbitrary decryption; the key, ciphertext and message sets need not be finite. Suppose it is perfectly secret in the sense that all messages have the same ciphertext law: for all messages $m_0, m_1$, the law of $E(K, m_0)$ equals the law of $E(K, m_1)$, where $K$ is drawn by key generation and the law averages over $K$ and the randomness of encryption.

Consider an adversary whose coins are drawn from an arbitrary probability distribution and which, as a function of its coins, chooses a challenge pair $(m_0, m_1)$ and then, given a ciphertext, outputs a guess bit, making no encryption queries in either stage; its computation is otherwise unrestricted. Let $\mathrm{Adm}$ be any relation on messages such that the adversary chooses an $\mathrm{Adm}$-pair at every value of its coins of positive probability. In the one-time semantic-security experiment, a key $K$, the adversary's coins and a uniform bit $b$ are drawn independently, the adversary receives a sample of $E(K, m_b)$ and outputs a guess. Then the adversary's advantage $\bigl|\Pr[\text{guess} = b] - \tfrac12\bigr|$ is $0$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- When the ciphertext laws of $m_0$ and $m_1$ are only known to coincide for $\mathrm{Adm}$-pairs (for instance pairs of equal length, for a cipher that reveals the length), the advantage of every such adversary is still $0$ ([zero one-time advantage from equal admissible ciphertext laws](../../security-games/generic-security-games/cpa-advantage-eq-zero-of-equal-admissibl.md)).

The source also states, for the one-time pad and the variable-length one-time pad: "Thus, if E is the one-time pad (see Example 2.1), we have SSadv[A, E] = 0 for all adversaries A; in particular, the one-time pad is semantically secure. Because the definition of semantic security is a bit more forgiving with regard to variable length message spaces, it is also easy to see that if E is the variable length one-time pad (see Example 2.2), then SSadv[A, E] = 0 for all adversaries A" (Boneh and Shoup, §2.2.2, Example 2.9), where "SSadv[A, E] := |Pr[W0] − Pr[W1]|", $W_b$ being the event that $A$ outputs $1$ in Experiment $b$ (Attack Game 2.1), and "SSadv[A, E] = 2 · SSadv∗[A, E]" (Theorem 2.10), with SSadv∗[A, E] $= |\Pr[W] - \tfrac12|$, $W$ being the event that $A$ wins the bit-guessing version (Attack Game 2.4), which is the advantage above.

## Sources

- C. E. Shannon, "Communication Theory of Secrecy Systems", Bell System Technical Journal 28(4), 1949, §10, Theorem 6.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, January 2023, <https://toc.cryptobook.us/book.pdf>, Definition 2.1 and Theorem 2.1, §2.2.2 (Attack Game 2.1 and Example 2.9) and §2.2.5 (Attack Game 2.4 and Theorem 2.10).
