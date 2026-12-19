# Rank-1 constraint systems

Let $F$ be a type. A rank-1 constraint system (R1CS) structure over $F$ is a tuple $(m, n, \ell, A, B, C)$ of natural numbers $m, n, \ell$ with $\ell < n$ and matrices $A, B, C \in F^{m \times n}$. No other bound is assumed: $m = 0$, where the three matrices have no rows, $\ell = 0$ and $n = \ell + 1$, the least $n$ allowed, are all included.

## Remarks

The source's claims beyond the statement above. Kothapalli, Setty and Tzialla (*Nova*, CRYPTO 2022, Section 1.1, p. 361) identify R1CS satisfiability as NP-complete. Setty (*Spartan*, CRYPTO 2020, Section 2.1, after Definition 2.2) explains how R1CS matrices can represent both kinds of gates in an arithmetic circuit: additions and multiplications.

Other pages state these related results. An instance of an R1CS structure $(m, n, \ell, A, B, C)$ over $F$ is a vector $x \in F^{\ell}$ ([R1CS instance](instance.md)), and a witness is a vector $W \in F^{n - \ell - 1}$ ([R1CS witness](witness.md)). When $F$ has a distinguished element $1$, they give the vector $z = (W, 1, x) \in F^n$ ([The vector $z = (W, 1, x)$](z.md)). When $F$ is a non-associative semiring, the pair $(x, W)$ is satisfying iff $(Az) \circ (Bz) = Cz$, where $\circ$ is the entrywise (Hadamard) product ([Satisfying pair](is-satisfying.md)).

## Sources

- Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for CRYPTO 2022: Section 4.1, Definition 10, p. 371. There the three matrices are square, $A, B, C \in F^{m \times m}$ with $m > \ell$, over a finite field, and the source's $n$ is a bound on the number of nonzero entries of each matrix; the shape $F^{m \times n}$ with $\ell < n$ is chosen here.
- Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup", CRYPTO (2020), IACR ePrint 2019/550.
