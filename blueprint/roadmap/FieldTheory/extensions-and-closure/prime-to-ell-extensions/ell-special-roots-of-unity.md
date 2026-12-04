# Roots of unity in ell-special fields

Let ell be prime. If a field k of characteristic different from ell has no nontrivial finite extension of degree coprime to ell, then k contains all ell-th roots of unity.

## Proof sketch

For any nonidentity ell-th root zeta in an algebraic closure, its minimal polynomial divides 1+X+...+X^(ell−1). Its degree is positive and at most ell−1, hence coprime to the prime ell. The no-prime-to-ell-extension property forces k(zeta)=k. The identity root is already in k.

## Depends on

- [Finite field extensions and their degrees](finite-field-extension.md)
- [Every field has an algebraic closure](../algebraic-closure-existence.md)

## Proof depends on

- [Tower law for degrees of field extensions](../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Degree of an algebraic simple extension](../minimal-polynomials-and-integrality/simple-extension-degree.md)

## Sources

- Haesemeyer–Weibel, The Norm Residue Theorem in Motivic Cohomology, Annals of Mathematics Studies 200 (2019) — [source edition](https://press.princeton.edu/books/hardcover/9780691181820/the-norm-residue-theorem-in-motivic-cohomology), Definition1.9; transfer argument1.2 roots-of-unity reduction.
- J. S. Milne, Fields and Galois Theory, version 5.10 (September 2022) — [source edition](https://www.jmilne.org/math/CourseNotes/FT.pdf), Chapter2 minimal polynomials and simple extensions; Chapter5 cyclotomic-polynomial construction.
