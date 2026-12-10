# Over a finite field there is a monic irreducible polynomial of every degree

Let $\mathbb{F}_q$ be a finite [field](../../../Algebra/rings-and-fields/field.md) with $q$ elements and let $n \ge 1$ be an integer. Then $\mathbb{F}_q[X]$ contains a monic irreducible polynomial of degree $n$; every monic irreducible polynomial of degree $n$ in $\mathbb{F}_q[X]$ divides $X^{q^n} - X$; and $X^{q^n} - X$ is separable, that is, it has no repeated root in any extension field of $\mathbb{F}_q$. In particular, every irreducible polynomial in $\mathbb{F}_q[X]$ is separable.

## Remarks

For $q = p$ prime, Conrad proves the existence statement with the extra property that the class of $X$ generates the nonzero elements of $\mathbb{F}_p[X]/(\pi)$ (Corollary 2.3, p. 4), and the divisibility and separability statements (Theorem 2.5, p. 4, with the separability of $X^{p^n} - X$ from the proof of Theorem 2.2, pp. 3–4). The case $q = 2$ of the existence statement is [Monic irreducible binary polynomials exist in every degree](../searching-for-irreducible-polynomials-over-gf-2/exists-monic-irreducible-zmod-two.md).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [The Galois field with pⁿ elements](../finite-field-existence.md)
- [Every extension of finite fields is simple](extensions-are-simple.md)
- [An irreducible of degree $d$ over $\mathbb{F}_q$ divides $X^{q^n} - X$ exactly when $d$ divides $n$](irreducible-divides-x-pow-q-pow-n-sub-x-iff.md)

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Theorem 5.1, p. 10, stated there as the analogue over $\mathbb{F}_q$ of Corollary 2.3 and Theorem 2.5 (p. 4), with its proof left to the reader.
