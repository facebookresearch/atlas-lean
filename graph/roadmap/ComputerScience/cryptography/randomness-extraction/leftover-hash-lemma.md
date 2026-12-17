# Leftover hash lemma

Let $H$ be a keyed hash function over finite sets $(K, S, T)$ that is a $(1 + \alpha)/N$-UHF, where $N = |T|$. Let $k, s_1, \dots, s_m$ be mutually independent random variables, where $k$ is uniformly distributed over $K$ and each $s_i$ has law $\mu_i$ with guessing probability at most $\gamma$. Then the statistical distance between $(k, H(k, s_1), \dots, H(k, s_m))$ and the uniform distribution on $K \times T^m$ is at most $\frac{m}{2}\sqrt{N\gamma + \alpha}$.

The joint law of $(s_1, \dots, s_m)$ is a law $\nu$ on $S^m$ whose masses are the products of those of $\mu_1, \dots, \mu_m$, and $k$ is drawn independently of it.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, 2017, <https://toc.cryptobook.us/>, Theorem 8.11
- J. Håstad, R. Impagliazzo, L. A. Levin and M. Luby, "A pseudorandom generator from any one-way function", *SIAM Journal on Computing* 28(4):1364–1396, 1999, Lemma 4.8 (the hashing lemma, in Rényi-entropy form)
