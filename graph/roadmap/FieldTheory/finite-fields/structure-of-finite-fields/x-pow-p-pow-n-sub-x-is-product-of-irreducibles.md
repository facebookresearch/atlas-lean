# $X^{p^n} - X$ is the product of the monic irreducibles over $\mathbb{F}_p$ of degree dividing $n$

Let $p$ be a prime and $n \ge 1$ an integer. In the polynomial ring $\mathbb{F}_p[X]$ over the [field](../../../Algebra/rings-and-fields/field.md) $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$, the monic irreducible factors of $X^{p^n} - X$ are exactly the monic irreducible polynomials whose degree divides $n$, and each of them occurs exactly once in the factorization of $X^{p^n} - X$ into monic irreducible polynomials.

## Remarks

Milne states the half for one factor: a monic irreducible $f \in \mathbb{F}_p[X]$ of degree $d$ with $d \mid n$ occurs exactly once as a factor of $X^{p^n} - X$ (Corollary 4.22, p. 54). For $n = 1, 2, 3, 4$ and $p = 2$, Conrad lists these factorizations (Example 2.6, p. 4).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [An irreducible of degree $d$ over $\mathbb{F}_q$ divides $X^{q^n} - X$ exactly when $d$ divides $n$](irreducible-divides-x-pow-q-pow-n-sub-x-iff.md)
- [A field with $p^n$ elements is a splitting field of $X^{p^n} - X$ over $\mathbb{F}_p$](splitting-field-of-x-pow-q-sub-x.md)

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Section 2, the paragraph after Example 2.6, p. 4, which identifies the irreducible factors as the irreducibles of degree dividing $n$, each occurring once, by Theorem 3.3 (p. 6) and the separability of $X^{p^n} - X$ (proof of Theorem 2.2, p. 4).
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 4, Corollary 4.22, p. 54.
