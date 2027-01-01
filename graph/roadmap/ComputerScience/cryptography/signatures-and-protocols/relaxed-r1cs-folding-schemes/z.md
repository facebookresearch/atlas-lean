# The vector $z = (W, 1, x)$

Let $F$ be a type with a distinguished element $1$. For an R1CS
structure $(m, n, \ell, A, B, C)$ over $F$, an instance $x \in F^{\ell}$ and a witness
$W \in F^{n - \ell - 1}$, the vector $z = (W, 1, x) \in F^n$ lists the entries of $W$, then the
entry $1$, then the entries of $x$: with indices from $0$, $z_i = W_i$ for $i < n - \ell - 1$,
$z_{n - \ell - 1} = 1$ and $z_{n - \ell + j} = x_j$ for $j < \ell$. For $\ell = 0$ the instance is
empty and $z = (W, 1)$; for $n = \ell + 1$ the witness is empty and $z = (1, x)$.

## Sources

- Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for CRYPTO 2022: Section 4.1, Definition 10, p. 371, where the vector is $Z = (W, x, 1)$; the order $(W, 1, x)$ is chosen here.
