# Kaplan's formula for a ternary cyclotomic coefficient

Let $2<p<q<r$ be primes. Write $a_d(i)=[X^i]\Phi_d(X)$ for the coefficient of the $d$th cyclotomic polynomial, zero above its degree. For every integer $k\ge 0$,

$$
a_{pqr}(k)=\sum_{m=0}^{p-1}\bigl(b_k(f_k(m))-b_k(f_k(m+q))\bigr).
$$

Here $f_k(j)$ is the least nonnegative residue of $r^{-1}(k-j)$ modulo $pq$. For $0\le i<pq$, the weight $b_k(i)$ is $a_{pq}(i)$ if $ri\le k$ and zero otherwise.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Residues and cutoff weights in Kaplan's formula](kaplan-cutoff.md)
- [Polynomial coefficients](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree and integrality of the cyclotomic polynomial](../../../../FieldTheory/galois-theory/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)

## Sources

- Y. Gallot and P. Moree, [*Neighboring ternary cyclotomic coefficients differ by at most one*](https://arxiv.org/pdf/0810.5496v1), *Journal of the Ramanujan Mathematical Society* **24** (2009), 235–248. Locations in arXiv:0810.5496v1: §3, Lemma 1 attributed there to Nathan Kaplan, equation (2), p. 3.
