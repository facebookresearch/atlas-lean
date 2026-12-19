# Unclonable encryption

An *unclonable encryption* scheme encrypts a classical message $m$ under a classical key $k$ into a quantum ciphertext $\rho_{k,m}$. Precisely, for an encryption family indexed by a security parameter $n$, key generation samples a classical key (not necessarily uniformly), and encryption prepares a normalized quantum state of a finite-dimensional register for each key and each classical message of $\ell(n)$ bits; the message length and the register sizes may depend on $n$.

An *attack* consists of a splitting channel, applied to the ciphertext, producing a bipartite state for two non-communicating parties (local ancillas and shared randomness may be part of its output), followed by local measurements (POVMs) of each party, which are chosen after the key is revealed to both. The splitter receives neither the key nor the plaintext or challenge bit. All finite-dimensional channels and POVMs are allowed, with no computational restriction.

- **Search security**: for every attack there is $\varepsilon \ge 0$ with superpolynomial decay in $n$ such that, for an independently uniform message $m$, the probability that both parties output $m$ is at most $2^{-\ell(n)} + \varepsilon(n)$.
- **Indistinguishability security**: for every attack and every two fixed messages of equal length, there is such an $\varepsilon$ such that, with a fair bit $b$ sampled independently of the key and the first or second message encrypted according to $b$, the probability that both parties output $b$ is at most $1/2 + \varepsilon(n)$.

The two notions are predicates on the encryption family; they do not assert that a given family is secure, and decryption correctness is a separate condition on a scheme.

## Sources

- Anne Broadbent, Sébastien Lord, "Uncloneable Quantum Encryption via Oracles", TQC 2020, LIPIcs 158, Article 4, <https://doi.org/10.4230/LIPIcs.TQC.2020.4>. The fixed-message-pair formulation with unrestricted finite channels and measurements is an adaptation, not the exact Broadbent–Lord experiment.
