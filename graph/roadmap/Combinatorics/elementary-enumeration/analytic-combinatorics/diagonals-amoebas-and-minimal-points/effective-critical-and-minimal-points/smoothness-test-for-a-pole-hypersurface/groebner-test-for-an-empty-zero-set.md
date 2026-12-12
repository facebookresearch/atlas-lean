# Gröbner test for an empty zero set

Let $k$ be a field with algebraic closure $\bar k$, let $f_1,\ldots,f_m\in k[x_1,\ldots,x_n]$ generate the ideal $I$, fix a monomial order, and let $G$ be a [Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md) of $I$ whose elements all have leading coefficient $1$. Then the system

$$f_1=\cdots=f_m=0$$

has no solution in $\bar k^{\,n}$ if and only if $1\in G$.

## Depends on

- [Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)

## Proof depends on

- [Hilbert's Nullstellensatz](../../../../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md)
- [A Gröbner basis generates its ideal](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/span-eq.md)

## Sources

- F. Winkler, *Commutative Algebra and Algebraic Geometry*, lecture notes, Johannes Kepler University Linz, summer semester 2020, Chapter 2, *Elimination theory*, <https://www3.risc.jku.at/education/courses/ss2020/caag/02-elimination.pdf>, which takes its material from F. Winkler, *Polynomial Algorithms in Computer Algebra*, Springer (1996), Sec. 2.2, Theorem 2.2.3 (for a normed Gröbner basis $G$ of $I$, the system is unsolvable in $\bar K$ if and only if $1\in G$), p. 19.
