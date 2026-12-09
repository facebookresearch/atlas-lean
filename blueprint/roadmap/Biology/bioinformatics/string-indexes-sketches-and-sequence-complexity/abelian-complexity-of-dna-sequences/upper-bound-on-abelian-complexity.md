# Upper bound on abelian complexity

This page is about the abelian complexity of a finite DNA word, which counts how many distinct letter-count vectors the word's factors of a given length have. It asks how large that count can be for a given window length.

Let $\Omega = \{A, C, G, T\}$ and let $\omega$ be a finite DNA word over $\Omega$ of length $|\omega|$. A factor of $\omega$ is a block of consecutive letters of $\omega$, and for a word $\mu$ and a letter $X \in \Omega$, $|\mu|_X$ is the number of occurrences of $X$ in $\mu$. The Parikh vector of a word $\mu$ is

$$\psi(\mu) = \left(|\mu|_A, |\mu|_C, |\mu|_G, |\mu|_T\right),$$

and the abelian complexity of $\omega$ is

$$\rho^{ab}_\omega(n) = \#\{\psi(\mu) : \mu \text{ a factor of } \omega,\ |\mu| = n\},$$

that is, the number of distinct Parikh vectors of the factors of $\omega$ of length $n$. Here $\binom{n+3}{3}$ is the binomial coefficient.

**Theorem.** For every finite word $\omega$ and $1 \le n \le |\omega|$,

$$1 \le \rho^{ab}_\omega(n) \le \binom{n+3}{3} = \frac{(n+3)(n+2)(n+1)}{6}.$$

## Expansion

A Parikh vector of a length-$n$ word over a 4-letter alphabet is a composition of $n$ into four nonnegative parts. There are $\binom{n+3}{3}$ such compositions (stars and bars), which gives the bound.

## Sources

- C. Wu, J. Chen, Y. Liu and X. Hu, "Improved prediction of regulatory element using hybrid abelian complexity features with DNA sequences", *International Journal of Molecular Sciences* 20 (2019), 1704, Section 3.4, Theorem 2. <https://doi.org/10.3390/ijms20071704> (PMC6480087)
