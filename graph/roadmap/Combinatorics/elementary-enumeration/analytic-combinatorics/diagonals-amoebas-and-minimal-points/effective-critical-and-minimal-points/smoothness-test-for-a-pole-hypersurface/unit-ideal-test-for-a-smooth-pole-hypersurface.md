# Unit-ideal test for a smooth pole hypersurface

Let $K\subseteq\mathbb C$ be a subfield, $d\ge1$, and let $q\in K[z_1,\ldots,z_d]$ be nonconstant and square-free over $\mathbb C$: up to a nonzero constant factor, $q$ is its own square-free part, the product of its distinct irreducible factors over $\mathbb C$. Let $V=\{z\in\mathbb C^d:q(z)=0\}$, let

$$J=(q,\partial_1q,\ldots,\partial_dq)\subseteq K[z_1,\ldots,z_d],$$

where $\partial_j=\partial/\partial z_j$, fix a monomial order, and let $G$ be the [reduced Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/reduced-groebner-basis.md) of $J$ ([unique](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/uniqueness-of-the-reduced-groebner-basis.md)). The following are equivalent:

1. $V$ is [smooth](smooth-points-of-a-pole-hypersurface.md): $q,\partial_1q,\ldots,\partial_dq$ have no common zero in $\mathbb C^d$;
2. $J$ is the unit ideal $K[z_1,\ldots,z_d]$;
3. $1\in G$;
4. $G=\{1\}$.

When they hold, $V$ is a complex submanifold of $\mathbb C^d$ of dimension $d-1$ near each of its points. The test includes the points of $V$ with zero coordinates, and it uses the square-free polynomial $q$, not a polynomial with repeated factors such as a power of $q$.

## Depends on

- [Smooth points of a pole hypersurface](smooth-points-of-a-pole-hypersurface.md)
- [Reduced Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/reduced-groebner-basis.md)
- [Uniqueness of the reduced Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/uniqueness-of-the-reduced-groebner-basis.md)
- [Irreducible elements in a monoid](../../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Hilbert's Nullstellensatz](../../../../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md)
- [Gröbner test for an empty zero set](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/groebner-test-for-an-empty-zero-set.md)
- [Smooth points of a pole hypersurface are manifold points](smooth-points-are-manifold-points.md)

## Related topics

- [A zero of the reduced gradient is not a manifold point](zero-of-the-reduced-gradient-is-not-a-manifold-point.md): the converse, that $V$ is smooth when it is a complex submanifold of $\mathbb C^d$ near each of its points

## Sources

- R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge Studies in Advanced Mathematics 212, Cambridge University Press (2024), <https://doi.org/10.1017/9781108874144>; read in the authors' copy <https://acsvproject.com/PemantleWilsonMelczer23.pdf>, printed page numbers, §8.2.1, the system (8.1) and the paragraph after it, pp. 242–243: if a Gröbner basis of $\langle\tilde Q,\tilde Q_{z_1},\ldots,\tilde Q_{z_d}\rangle$ contains $1$ then the set of non-manifold points is empty and $\mathcal V$ is everywhere a smooth manifold.
- F. Winkler, *Commutative Algebra and Algebraic Geometry*, lecture notes, Johannes Kepler University Linz, summer semester 2020, Chapter 2, *Elimination theory*, <https://www3.risc.jku.at/education/courses/ss2020/caag/02-elimination.pdf>, which takes its material from F. Winkler, *Polynomial Algorithms in Computer Algebra*, Springer (1996), Theorem 2.2.3, p. 19 (a normed Gröbner basis contains $1$ exactly when the system has no solution over the algebraic closure), and the proof of Theorem 2.3.2, p. 28 ("If $I=R$, then obviously $G_1=G_2=\{1\}$" for the reduced Gröbner bases of the unit ideal).
- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, <https://sterk.win.tue.nl/algebra3/hoofd.pdf>, Theorem 1.6.4, p. 9 (uniqueness of the reduced Gröbner basis).
- S. Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts and Monographs in Symbolic Computation, Springer (2021), <https://doi.org/10.1007/978-3-030-67080-1>; read in the author's submitted manuscript (September 2020) <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>, numbering of that version, Sec. 5.2, Definition 5.2 (smooth points and smooth $\mathcal V$).
