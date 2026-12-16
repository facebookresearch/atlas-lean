# Approximate lattice problems GapSVP and SIVP

Let $\gamma:\mathbb N\to\mathbb R$ satisfy $\gamma(k)\ge 1$ for every $k$. For each $n>0$ and each real basis $b$ of Euclidean $n$-space, let $L$ be its integer span. Write $\lambda_1(L)$ for the length of a shortest nonzero lattice vector and $\lambda_n(L)$ for the least radius containing $n$ linearly independent lattice vectors.

For every real threshold $d$, $(b,d)$ is a YES input of GapSVP exactly when $\lambda_1(L)\le d$, and a NO input exactly when $\lambda_1(L)>\gamma(n)d$. Its promise is the union of these two sets. The acceptable SIVP outputs for $b$ are precisely the $n$-tuples of vectors in $L$ that are linearly independent over $\mathbb R$ and each have norm at most $\gamma(n)\lambda_n(L)$. They are not required to generate $L$ over $\mathbb Z$.

## Remarks

The source's claims beyond the statement above. Regev, Definition 2.6: “An instance of $\mathrm{GapSVP}_\gamma$ is given by an $n$-dimensional lattice $L$ and a number $d>0$” (small capitals not reproduced).

## Sources

- Oded Regev, "On Lattices, Learning with Errors, Random Linear Codes, and Cryptography", JACM (2009); STOC (2005).
- Chris Peikert, "Public-Key Cryptosystems from the Worst-Case Shortest Vector Problem", STOC (2009).
