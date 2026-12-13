# Authenticated encryption

A symmetric cipher provides *authenticated encryption* if it is CPA secure and has ciphertext integrity: no efficient adversary with an encryption oracle outputs, with non-negligible probability, a ciphertext not returned by the oracle that decrypts to a message (rather than to a rejection). *One-time* authenticated encryption restricts both games: in the CPA game the challenge ciphertext is the only encryption the adversary obtains (it makes no encryption-oracle queries in either stage), and in the ciphertext-integrity game the adversary makes at most one encryption query.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- M. Bellare and C. Namprempre, "Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm", Advances in Cryptology (ASIACRYPT 2000), LNCS 1976, 2000.
