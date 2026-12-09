# Minimal length for full abelian complexity

This page asks how long a finite DNA word must be for its abelian complexity to take the full value $\binom{i+3}{3}$ at every window length $i$ up to $m$. It is the abelian counterpart of the length needed for full subword complexity.

Let $\Omega = \{A, C, G, T\}$ and let $\omega$ be a finite DNA word over $\Omega$ of length $|\omega|$. A factor of $\omega$ is a block of consecutive letters of $\omega$, and for a word $\mu$ and a letter $X \in \Omega$, $|\mu|_X$ is the number of occurrences of $X$ in $\mu$. The Parikh vector of a word $\mu$ is

$$\psi(\mu) = \left(|\mu|_A, |\mu|_C, |\mu|_G, |\mu|_T\right),$$

and the abelian complexity of $\omega$ is

$$\rho^{ab}_\omega(n) = \#\{\psi(\mu) : \mu \text{ a factor of } \omega,\ |\mu| = n\},$$

that is, the number of distinct Parikh vectors of the factors of $\omega$ of length $n$. Here $\binom{i+3}{3}$ is the binomial coefficient, and $m \ge 1$ is a window length.

**Theorem.** If $\rho^{ab}_\omega(i) = \binom{i+3}{3}$ for $i = 1, \dots, m$, then

$$|\omega| \ge \binom{m+3}{3} + m - 1 .$$

For a sequence of length $1000$, this gives $m_0 = 16$ as the largest window length at which full abelian complexity is possible. That bound motivates discarding the low-$n$ end of the profile when abelian complexity values serve as features for predicting regulatory elements such as enhancers.

## Expansion

A word with full abelian complexity at window length $m$ has at least $\binom{m+3}{3}$ factors of length $m$, and so at least that many starting positions. Its length is therefore at least $\binom{m+3}{3} + m - 1$. This is the abelian analogue of the length $4^n + n - 1$ needed for full subword complexity, which underlies the finite-sequence estimate of topological entropy.

## Sources

- C. Wu, J. Chen, Y. Liu and X. Hu, "Improved prediction of regulatory element using hybrid abelian complexity features with DNA sequences", *International Journal of Molecular Sciences* 20 (2019), 1704, Section 3.4, Theorem 3. <https://doi.org/10.3390/ijms20071704> (PMC6480087)
