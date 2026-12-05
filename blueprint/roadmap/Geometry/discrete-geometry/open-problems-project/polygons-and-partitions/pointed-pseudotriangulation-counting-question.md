# The pointed pseudotriangulation counting question

**Question as posed (TOPP 40).** Fix a set $S$ of $n\ge 3$ planar sites with no three collinear. Let $p(S)$ count the pointed pseudotriangulations of $S$, equivalently the pseudotriangulations with minimum edge count for this same $S$. Let $t(S)$ count all ordinary straight-line triangulations of $S$, without a Delaunay condition. Is $p(S)\ge t(S)$ for every such $S$? Can equality occur when $S$ is not in convex position? Count subdivisions at the given sites, without identifying different edge sets by symmetry.

## Depends on

- [Pseudotriangulations and pointedness](pseudotriangulations-and-pointedness.md)
- [Edge count of a pseudotriangulation (pointedness and minimum edge count)](pseudotriangulation-edge-count.md)
- [Straight-line triangulation of a planar point set (definition only, without the Delaunay condition)](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

The question does not assume an answer.

## Convex position

If every site of $S$ is a vertex of the convex hull, all sites are pointed and all bounded sectors lie within hull angles smaller than $\pi$. Every pseudotriangle in such a subdivision therefore has exactly three vertices and is an ordinary triangle. Conversely, every triangulation of $S$ in convex position is a pointed pseudotriangulation. The two families coincide, so $p(S)=t(S)$ in this case.

## Related comparisons

Let $I$ be the set of interior sites. For $W\subseteq I$, let $\mathcal{P}_S(W)$ be the pseudotriangulations of $S$ whose pointed interior sites are **exactly** $W$. Then $\mathcal{P}_S(I)$ is the pointed family and $\mathcal{P}_S(\varnothing)$ is the ordinary triangulation family: a triangulation has no reflex sector at an interior site, and a pseudotriangulation with no pointed interior site has no bounded reflex sector anywhere. Conjecture 3.10 of the survey asks for the stronger one-site inequality $|\mathcal{P}_S(W)|\ge |\mathcal{P}_S(W\setminus\{w\})|$ for every $w\in W$. Iterating it would give the comparison between the two families, not settle the equality question.

The survey's Theorem 3.7 instead compares $p(S)$ with the pointed count for a convex set of the same size. That minimizes a count across different point sets; it does not compare $p(S)$ with $t(S)$ for the same $S$.

## Sources

- [The Open Problems Project, problem 40](https://topp.openproblem.net/p40), revision of 31 August 2002: statement and conjectured equality characterization.
- G. Rote, F. Santos and I. Streinu, [*Pseudo-Triangulations — A Survey*](https://arxiv.org/pdf/math/0612672), arXiv:math/0612672v2, §3.4, pp. 18–20: convex position, Theorem 3.7, the exact pointedness strata and Conjecture 3.10.
