# Reduced Gröbner basis

Let $k$ be a field, fix a [monomial order](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/monomial-order.md) on $k[x_1,\ldots,x_n]$, and let $I$ be an ideal. A [Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md) $G$ of $I$ is reduced when

1. every $g\in G$ is monic: its leading coefficient is $1$; and
2. for all $g\ne h$ in $G$, no nonzero term of $h$ is divisible by the leading monomial of $g$.

## Depends on

- [Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Monomial order](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/monomial-order.md)

## Sources

- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, <https://sterk.win.tue.nl/algebra3/hoofd.pdf>, Definition 1.6.3, p. 9: a reduced Gröbner basis satisfies (i) $\operatorname{lc}(f)=1$ for all $f\in G$ and (ii') no nonzero term of $f$ lies in $(\operatorname{lt}(G-\{f\}))$ for all $f\in G$.
- F. Winkler, *Commutative Algebra and Algebraic Geometry*, lecture notes, Johannes Kepler University Linz, summer semester 2020, Chapter 2, *Elimination theory*, <https://www3.risc.jku.at/education/courses/ss2020/caag/02-elimination.pdf>, which takes its material from F. Winkler, *Polynomial Algorithms in Computer Algebra*, Springer (1996), Definition 2.1.9, p. 15: $G$ is reduced if no element of $G$ can be reduced by another, and normed if every element has leading coefficient $1$.
