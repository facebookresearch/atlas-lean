# Semantic security implies security against message recovery

Let a cipher have message space $\{0,1\}^{L}$ and be one-time semantically secure. Then every efficient adversary, given the encryption of a uniform message $m$, outputs $m$ with probability at most $2^{-L} + \mathrm{SSadv}$ for a semantic-security adversary whose running time exceeds that of the recovery adversary by at most the time of sampling two uniform $L$-bit messages and comparing two $L$-bit strings. The hypothesis that all messages have the same length is necessary: for $M = \{0, 00\}$ and the identity cipher every admissible pair is trivial while message recovery succeeds with probability $1/2$ more than guessing.

More precisely, let $L$ be a nonnegative integer and $A$ any [recovery adversary](mradversary.md). The following bounds on [message recovery](mr-exp.md) allow any [private-key scheme](../../security-games/generic-security-games/symm-enc-scheme.md) on $L$-bit strings, with arbitrary key distribution and possibly randomized encryption. Neither requires correct decryption. For $L=0$ the sole message is the empty string and guessing already succeeds with probability $1$.

- **Per adversary.** The bound $2^{-L} + \mathrm{SSadv}$ holds even without a security assumption. The [one-time adversary built from $A$](to-ssadversary.md) makes no encryption queries. Its [distinguishing advantage](../../security-games/games-and-advantages/advantage.md) is $\mathrm{SSadv} = |\Pr[W_0] - \Pr[W_1]|$, where for $b \in \{0,1\}$, $W_b$ is the event that it outputs $1$ when the challenger encrypts message $m_b$ of its pair $(m_0,m_1)$. The construction specifies the overhead explicitly: two samples and one comparison in addition to one run of $A$. The theorem does not use a separate model of running time.
- **Statistical security.** For any real $\varepsilon$, the bound is $2^{-L} + \varepsilon$ if the scheme's [one-time view](one-time-pke.md) has [semantic security with error $\varepsilon$](../../security-games/semantic-security-and-indistinguishability/semantically-secure.md) for the coin distribution of $A$, constant length $L$, no side information and guesses in $\{0,1\}^L$. This security condition quantifies over all adversaries, not just efficient ones.

For the one-key identity cipher on $\{0,00\}$, admissibility means equal bit lengths. Every one-time adversary that makes no encryption queries and chooses an admissible pair for each coin outcome of positive probability has advantage zero. With bit length as the length function, the one-time view is semantically secure with error zero for every coin distribution, every side-information type and every guess type with decidable equality. Yet returning the ciphertext recovers a uniform message with probability $1$, compared with $1/2$ for guessing.

## Proof sketch

The semantic-security adversary submits two independent uniform messages, runs the recovery adversary on the challenge, and outputs $1$ iff it recovers $m_1$. In the experiment with $m_0$ the recovery adversary sees an encryption independent of $m_1$, so it outputs $m_1$ with probability $2^{-L}$.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
