# Bass–Tate residue exactness for a rational function field

For every field $F$ and $n\ge1$, $0\to K_n^M(F)\to
K_n^M(F(t))\xrightarrow{\oplus_p\partial_p}\bigoplus_{p}K_{n-1}^M(F[t]/p)\to 0$ is split
exact, where $p$ ranges over monic irreducible polynomials. The split retraction is
specialization at infinity using the parameter $t^{-1}$.

## Proof sketch

Filter symbols by polynomial degree. Lifting degree-less-than-deg(p) representatives
gives the inverse residue map on each associated graded piece; Steinberg reduction
proves it is well defined. Induct on the degree and take the union.

## Depends on

- [Discrete-valuation residues in Milnor K-theory](milnor-k-discrete-valuation-residue.md)

## Sources

- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), III Theorem 7.4 and Lemmas 7.4.1–7.4.2.
