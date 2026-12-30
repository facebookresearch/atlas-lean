# Schnorr identification is secure against direct attacks

Let $\mathbb{G}$ be a cyclic group of prime order $q$ with generator $g$, and consider Schnorr's identification protocol with challenges uniform in a set $C \subseteq \mathbb{Z}_q$ of size $N$. For every impersonation adversary $A$ in the direct-attack game with advantage $\varepsilon$ there is a discrete-logarithm algorithm $B$, running in about twice the time of $A$, with advantage $\varepsilon'$ satisfying $\varepsilon' \ge \varepsilon^2 - \varepsilon/N$; hence $\varepsilon \le 1/N + \sqrt{\varepsilon'}$. Under the discrete logarithm assumption and with superpolynomial $N$, the protocol is secure against direct attacks; since it is honest-verifier zero knowledge, it is also secure against eavesdropping attacks.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, 2017, <https://toc.cryptobook.us/>, Theorem 19.1
