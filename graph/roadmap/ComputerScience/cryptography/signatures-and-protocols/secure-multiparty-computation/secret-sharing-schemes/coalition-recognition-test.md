# Recognizing authorized coalitions with a secret-sharing scheme

Let $\mathcal{A}$ be a monotone access structure on finite coalitions of an arbitrary party type $\mathcal{P}$, that is, an upward-closed family of finite subsets of $\mathcal{P}$ (the authorized coalitions). A secret-sharing scheme for $\mathcal{A}$ with finite nonempty secret space $Z$ draws randomness $\rho$ from a fixed distribution and gives each party $P$ the share $\sigma_P = \mathrm{share}_P(z, \rho)$. It is *perfectly correct* if every authorized finite coalition $S$ has a reconstruction map $\mathrm{reconstruct}_S$ returning $z$ from $(\sigma_P)_{P \in S}$ for every $z$ and $\rho$, and *perfectly private* if for every unauthorized finite coalition $S$ the distribution of $(\sigma_P)_{P \in S}$ is the same for all secrets. Given any deterministic guess map $g$ from the view $(\sigma_P)_{P \in S}$ to $Z$, the *recognition test* draws a uniform secret $z \in Z$ and randomness $\rho$, computes the restricted shares, and accepts iff $g$ returns $z$. For every finite coalition $S$ (including $S = \emptyset$): (1) if $S$ is authorized, the test using the scheme's reconstruction $\mathrm{reconstruct}_S$ accepts with probability $1$; (2) if $S$ is unauthorized, the test accepts with probability **exactly** $1/|Z|$ for **every** deterministic guess map $g$; (3) when $|Z| \ge 2$, the test using $\mathrm{reconstruct}_S$ accepts with probability $1$ if and only if $S$ is authorized.

## Proof sketch

For unauthorized $S$ the view is independent of the uniform secret, so any function of the view equals it with probability $1/|Z|$.

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.

The source defines the ambient party set as finite (Definition 22.18) and tests the scheme's combiner; the extension to finite coalitions of an arbitrary party type and the exact $1/|Z|$ equality for every deterministic unauthorized-view guess are derived here.
