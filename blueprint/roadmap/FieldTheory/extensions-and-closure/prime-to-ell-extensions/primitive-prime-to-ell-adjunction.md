# Prime-to-ell adjunction over an algebraic extension

Let ell be prime. Let L/k be a prime-to-ell algebraic extension. If alpha is algebraic over L and its minimal polynomial over L has degree coprime to ell, then L(alpha)/k is prime to ell.

## Proof sketch

Put the finitely many polynomial coefficients in a finite intermediate field M0/k. The polynomial is irreducible over every finite intermediate M containing M0, since a factorization there would be a factorization over L. Thus [M(alpha):M] is its fixed prime-to-ell degree. Every finite intermediate field of L(alpha)/k is contained in some M(alpha); the tower law makes its degree divide [M:k] times that fixed degree.

## Depends on

- [Algebraic extensions with prime-to-ell finite degrees](prime-to-ell-algebraic-extension.md)

## Proof depends on

- [Tower law for degrees of field extensions](../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Finitely many algebraic elements generate a finite extension](../finite-algebraic-adjoin.md)
- [Degree of an algebraic simple extension](../minimal-polynomials-and-integrality/simple-extension-degree.md)

## Sources

- Haesemeyer–Weibel, The Norm Residue Theorem in Motivic Cohomology, Annals of Mathematics Studies 200 (2019) — [source edition](https://press.princeton.edu/books/hardcover/9780691181820/the-norm-residue-theorem-in-motivic-cohomology), Definition1.9 and the maximal prime-to-ell extension assertion, expanded using finite polynomial coefficient descent.
- J. S. Milne, Fields and Galois Theory, version 5.10 (September 2022) — [source edition](https://www.jmilne.org/math/CourseNotes/FT.pdf), Chapter1 Proposition1.20; Chapter2 simple-extension/minimal-polynomial construction.
