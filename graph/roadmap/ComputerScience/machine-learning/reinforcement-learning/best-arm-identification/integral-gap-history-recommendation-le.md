# Expected deployment loss after cyclic exploration

Let the $k\ge1$ arms have means
$\mu_i$ and $1$-sub-Gaussian centered rewards. For $n\ge k$, pull the arms cyclically and let
$J$ be the least maximizer of their empirical means in the resulting history of $n$ observations.
Write $\Delta_i=\max_j\mu_j-\mu_i$. For every cutoff $x\ge0$, expectation under the canonical
history law of the cyclic policy satisfies

$$\mathbb E\Delta_J\le x+\sum_{i:\Delta_i>x}\Delta_i\exp(-\lfloor n/k\rfloor\Delta_i^2/4).$$

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Theorem 33.1 (pp. 403–404) for Algorithm 20 (p. 404), before minimization over the cutoff.
