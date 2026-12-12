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
- R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge Studies in Advanced Mathematics 212, Cambridge University Press (2024), <https://doi.org/10.1017/9781108874144>; read in the authors' copy <https://acsvproject.com/PemantleWilsonMelczer23.pdf>, printed page numbers, §8.1, p. 240: for a Gröbner basis $G$ of $I$, $\mathbf V(I)$ is empty if and only if $G$ contains the constant $1$, by Hilbert's Nullstellensatz.
