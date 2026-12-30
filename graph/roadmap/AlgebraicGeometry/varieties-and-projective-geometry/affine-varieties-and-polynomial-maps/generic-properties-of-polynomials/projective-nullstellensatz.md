# The projective Nullstellensatz in terms of monomials

Let $n,r\ge 0$ be integers and let $f_1,\ldots,f_r$ be homogeneous polynomials in
$R=\mathbb{C}[x_0,\ldots,x_n]$. The monomials occurring in any one $f_i$ have the
same total degree, but the degrees may differ from one polynomial to another. Constants and
the zero polynomial are allowed. Write $I=(f_1,\ldots,f_r)$ for the ideal of all
sums $\sum_{i=1}^r g_i f_i$ with $g_i\in R$.

The polynomials have a common zero in $\mathbb{P}^n(\mathbb{C})$ if and only if
for every integer $k\ge 0$ there are nonnegative integers $a_0,\ldots,a_n$ such that

$$
a_0+\cdots+a_n=k \qquad\text{and}\qquad x_0^{a_0}\cdots x_n^{a_n}\notin I.
$$

A common zero is a point represented by a nonzero vector on which every $f_i$
vanishes. The only monomial tested at $k=0$ is $1$. For $r=0$ every projective
point is a common zero and $I=(0)$.

## Depends on

- [Projective space](../../degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)

## Proof depends on

- [Hilbert's Nullstellensatz](../../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md)
- [From radical containment to containment of a power](../../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/power-containment-from-radical-containment.md)

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Springer, 2021, [September 2020 submitted manuscript](https://melczer.ca/files/Melczer-SubmittedManuscript.pdf), §5.3.4, Definitions 5.10, 5.12 and 5.13, pp. 236–238. The first paragraph of the proof of Proposition 5.12, p. 238, states the monomial criterion for the specialized polynomials. Melczer cites David Mumford, *Algebraic Geometry I: Complex Projective Varieties*, Springer-Verlag, 1976, Corollary 2.3 (not read; unverified), and David Cox, John Little and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 3rd ed., Springer, 2007, Chapter 8, §3 (not read; unverified).
- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), course notes, v6.10 (11 November 2024), §6a, pp. 131–133, especially Proposition 6.2(a), and §7d, Theorem 7.29 and its proof, pp. 167–168, for the graded-ideal formulation in terms of all homogeneous polynomials of sufficiently large degree.
