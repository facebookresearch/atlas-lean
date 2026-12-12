# Uniqueness of the reduced Gröbner basis

Let $k$ be a field and fix a monomial order on $k[x_1,\ldots,x_n]$. Every ideal $I$ of $k[x_1,\ldots,x_n]$ has exactly one [reduced Gröbner basis](reduced-groebner-basis.md), and it is finite. Consequently two ideals are equal if and only if they have the same reduced Gröbner basis for the chosen order.

## Depends on

- [Reduced Gröbner basis](reduced-groebner-basis.md)

## Proof depends on

- [Every ideal of a polynomial ring has a finite Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/existence-of-groebner-bases.md)
- [Division algorithm for multivariate polynomials](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/division-algorithm.md)

## Sources

- F. Winkler, *Commutative Algebra and Algebraic Geometry*, lecture notes, Johannes Kepler University Linz, summer semester 2020, Chapter 2, *Elimination theory*, <https://www3.risc.jku.at/education/courses/ss2020/caag/02-elimination.pdf>, which takes its material from F. Winkler, *Polynomial Algorithms in Computer Algebra*, Springer (1996), Theorem 2.1.13 (every ideal in $K[X]$ has a unique finite normed reduced Gröbner basis), p. 15, with the transformation of a Gröbner basis by Theorem 2.1.12 before it, and the equality test for ideals in Sec. 2.2 (Solving ideal theoretic problems by Gröbner bases), p. 18.
- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, <https://sterk.win.tue.nl/algebra3/hoofd.pdf>, Theorem 1.6.4 (every nonzero ideal has a unique reduced Gröbner basis for a given monomial ordering) and 1.6.5 (equality of ideals), p. 9.
