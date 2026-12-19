# R1CS witness

Let $F$ be a type. A witness for an R1CS structure $(m, n, \ell, A, B, C)$
over $F$ is a vector $W \in F^{n - \ell - 1}$, given by its entries $W_i \in F$ for
$i < n - \ell - 1$. With $\ell < n$, the natural-number difference $n - \ell - 1$ is not truncated.
For $n = \ell + 1$ the only witness is the empty vector.

## Sources

- Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for CRYPTO 2022: Section 4.1, Definition 10, p. 371, where a witness lies in $F^{m - \ell - 1}$ for the size $m$ of the square matrices; with matrices of size $m \times n$ here, it lies in $F^{n - \ell - 1}$.
