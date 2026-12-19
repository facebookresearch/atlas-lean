# Residues and cutoff weights in Kaplan's formula

Let $2<p<q<r$ be primes and $k\ge 0$ an integer. For every integer $m$ let $f_k(m)$ be the representative in $\{0,\ldots,pq-1\}$ of the residue

$$
r^{-1}(k-m)\pmod{pq},
$$

where $r^{-1}$ denotes the multiplicative inverse modulo $pq$. For $0\le i<pq$ write $a_{pq}(i)$ for the coefficient of $X^i$ in the cyclotomic polynomial $\Phi_{pq}$, zero above the degree. Define

$$
b_k(i)=\begin{cases}
a_{pq}(i)&ri\le k,\\
0&ri>k.
\end{cases}
$$

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomial coefficients](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Cyclotomic polynomial via primitive roots over the complex numbers](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)
- [Degree and integrality of the cyclotomic polynomial](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)
- [Modular inverses from Bézout coefficients](../../../../NumberTheory/congruences/congruences-modular-arithmetic/modular-inverses-from-the-euclidean-algorithm/bezout-coeffs-are-inverses.md)

## Sources

- Y. Gallot and P. Moree, [*Neighboring ternary cyclotomic coefficients differ by at most one*](https://arxiv.org/pdf/0810.5496v1), *Journal of the Ramanujan Mathematical Society* **24** (2009), 235–248. Locations in arXiv:0810.5496v1: §3, Lemma 1, p. 3, with the coefficient convention on p. 1.
