# Ideal sum-of-uniforms output law of PRandInt

Let $n\ge 1$, $0\le t\le n$, and $\ell\ge 1$ be integers. Put $N=\binom{n}{t}$ and $\nu=\lceil\log_2 N\rceil$. The ideal integer output law of $\mathrm{PRandInt}(\ell)$ is the distribution of $S=\sum_{j=1}^{N}X_j$, where $X_1,\ldots,X_N$ are mutually independent and each is uniform on $\{0,\ldots,2^\ell-1\}$. Since $0\le S\le N(2^\ell-1)<2^{\ell+\nu}$, for an integer modulus $q>2^{\ell+\nu}$ the least nonnegative residue of $S$ modulo $q$ is $S$ itself.

## Depends on

None.

## Proof depends on

None.

## Sources

- Octavian Catrina and Amitabh Saxena, "Secure Computation with Fixed-Point Numbers", Financial Cryptography and Data Security (2010), LNCS 6052, DOI 10.1007/978-3-642-14577-3_6, §2.3, “Shared random values,” and Table 2.
