# The roots and leading coefficient after Graeffe iteration

Let $P$ be a complex polynomial of degree $n\ge2$, with leading coefficient $b_n\ne0$ and roots $z_1,\ldots,z_n$ listed with multiplicity. For $N\ge0$ Graeffe iterations, the result is

$$P^{[N]}(X)=b_n^{2^N}\prod_{j=1}^{n}\big(X-z_j^{2^N}\big).$$

In particular the first step squares each root and the leading coefficient. The list on the right counts every occurrence: if roots have the same image after powering, their occurrences are not discarded.

## Depends on

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Proof depends on

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [Nonconstant complex polynomials have a root](../../real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md)
- [Roots of a polynomial depend continuously on its coefficients](../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Expansion

The one-step proof identifies the leading term, factors the even–odd expression and accounts for colliding squared roots by perturbation. Repeated steps require the powered root multiset at each stage.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A simple near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v3), arXiv:1509.06231v3 (published version: J. Symbolic Comput. 86, 51–96); §3.2, Theorem 3 (factorization clause) and Algorithm 1 (iteration and leading coefficient), p. 13; §7.2, p. 52, for the multiplicity argument. The independent coefficient-norm bounds of Theorem 3 are not stated here.
