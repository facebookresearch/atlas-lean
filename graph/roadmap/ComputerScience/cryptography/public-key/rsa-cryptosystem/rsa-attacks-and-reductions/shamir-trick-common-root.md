# Shamir's trick: a common root from coprime exponents

Let $N > 0$, let $e, f$ be coprime natural numbers, let $w$ be a unit modulo $N$ and let $y$ be a residue modulo $N$ with $w^{e} \equiv y^{f} \pmod N$. There are $s \in \mathbb{N}$ and $t \in \mathbb{Z}$ with $es - ft = 1$ (from the extended Euclidean algorithm), and for every such pair $x = y^{s} w^{-t} \bmod N$ satisfies $x^{e} \equiv y \pmod N$; if $y$ is a unit, so is $x$. A single function, polynomial in the total binary-encoded length of $N$, $e$, $f$ and the canonical representatives of $w$ and $y$, returns $s$, the sign and magnitude of $t$, and the representative of $x$ in $\{0,\dots,N-1\}$.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 10.6.2, Theorem 10.6.
