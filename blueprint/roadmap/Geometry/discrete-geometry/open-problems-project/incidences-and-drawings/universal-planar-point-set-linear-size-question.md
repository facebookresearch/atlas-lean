# Can universal planar point sets have linear size?

For each natural number $n$, let $u(n)$ be the least cardinality of a finite
$n$-universal point set in the plane. A single set $P$ must work for every
simple planar graph on $n$ vertices, but the injective placement of the
vertices in $P$ may depend on the graph. The edges are drawn as straight
segments in a crossing-free embedding; not all sites of $P$ need be used.

The minimum is finite: there are finitely many simple graphs on a fixed
$n$-element vertex set. Choose one plane straight-line drawing of each planar
graph by the Fáry–Wagner theorem, and take the union of their vertex sites.
Also, $u(n)\ge n$ because each drawing uses $n$ distinct sites.

What is the growth of $u(n)$? In particular, is $u(n)=O(n)$? This is the
open question posed in TOPP 45.

## Depends on

- [Universal point set for planar graphs](../../../../GraphTheory/planar-graphs-and-minors/universal-point-sets-for-planar-graphs/is-universal-point-set.md)

## Proof depends on

This page asks the question; it does not assert a linear upper bound.

## Related results

- [Universal planar point sets need more sites than vertices for $n\ge 15$](universal-planar-point-set-lower-bound.md)
- [Planar graphs have subquadratic universal point sets](../../../../GraphTheory/planar-graphs-and-minors/universal-point-sets-for-planar-graphs/exists-subquadratic-universal-point-set-2.md)

## Sources

- [The Open Problems Project, problem 45](https://topp.openproblem.net/p45), “Statement,” “Status/Conjectures,” and the elementary lower bound in “Partial and Related Results.”
- J. Cardinal, M. Hoffmann and V. Kusters, [*On Universal Point Sets for Planar Graphs*](https://www.maths.tcd.ie/EMIS/journals/JGAA/accepted/2015/CardinalHoffmannKusters2015.19.1.pdf), JGAA 19(1) (2015), 529–547, §1, p. 530, for the Fáry–Wagner theorem and the definition of universality.
