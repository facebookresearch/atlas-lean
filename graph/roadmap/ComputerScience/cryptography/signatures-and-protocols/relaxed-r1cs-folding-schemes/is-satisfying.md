# Satisfying pair

Let $F$ be a non-associative semiring: a commutative additive monoid with
$0$ and a multiplication with $1$ that distributes over addition and has $0$ as an absorbing
element, not necessarily associative. For an R1CS structure $(m, n, \ell, A, B, C)$ over $F$, an
instance $x \in F^{\ell}$ and a witness $W \in F^{n - \ell - 1}$, the pair $(x, W)$ is satisfying
iff $(Az) \circ (Bz) = Cz$ for $z = (W, 1, x)$, where $\circ$ is the entrywise (Hadamard) product,
that is, $(Az)_i \, (Bz)_i = (Cz)_i$ for every $i < m$. The cases $\ell = 0$, with the empty
instance, and $n = \ell + 1$, with the empty witness, are included. For $m = 0$ there is no
condition, and every pair $(x, W)$ is satisfying.

## Sources

- Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for CRYPTO 2022: Section 4.1, Definition 10, p. 371, which states this condition for $Z = (W, x, 1)$; the order $(W, 1, x)$ of $z$ is chosen here.
