# Queries on a dynamic planar convex hull

A *dynamic planar convex hull* data structure maintains a finite set $S$ of points of $\mathbb{R}^2$ under insertions and deletions of points, and answers queries about the [convex hull](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md) $\operatorname{conv}(S)$ of the current set; $n$ denotes the current number of points. The queries below are defined when $S$ has at least three points, not all on one line, so that $\operatorname{conv}(S)$ is a convex polygon; the page uses only this case of the convex hull and defines no query for other sets. The four kinds of query are:

- an *extreme-point query* takes a direction $u \ne 0$ and returns a vertex of $\operatorname{conv}(S)$ that is extreme in direction $u$, one at which $x \mapsto \langle u, x \rangle$ attains its maximum over $\operatorname{conv}(S)$;
- a *tangent query* takes a point $q$, determines whether $q$ lies in $\operatorname{conv}(S)$, and, if $q$ lies outside $\operatorname{conv}(S)$, returns the two tangent lines of $\operatorname{conv}(S)$ through $q$, a *tangent line* being a line through $q$ and a vertex of $\operatorname{conv}(S)$ with $\operatorname{conv}(S)$ on one side of it;
- a *gift-wrapping query* takes a vertex of $\operatorname{conv}(S)$ and returns the two vertices of $\operatorname{conv}(S)$ adjacent to it;
- a *line-stabbing query* takes a line $\ell$ and returns the edges of $\operatorname{conv}(S)$ that $\ell$ intersects, at most two when $\ell$ passes through no vertex and contains no edge.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Remarks

The source's claims beyond the statement above. TOPP 12 notes: "(Note that two extreme-point queries suffice to determine whether a line intersects the convex hull, while a line-stabbing query determines where exactly the line intersects the convex hull if it does.)" (Statement).

## Related topics

- [Tangents from an external point to a convex polygon](../../convex-hull-algorithms/tangents-from-an-external-point-to-a-convex-polygon.md): the tangent lines from a point outside a static convex polygon.

## Sources

- G. S. Brodal and R. Jacob, "Dynamic planar convex hull", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2002), 617–626, doi:[10.1109/SFCS.2002.1181985](https://doi.org/10.1109/SFCS.2002.1181985); author copy at <https://cs.au.dk/~gerth/papers/focs02.pdf>: abstract (extreme-point queries in a given direction, tangent queries through a given point and queries for the neighboring points on the hull; "The extreme point queries can be used to decide whether or not a given line intersects the convex hull, and the tangent queries to determine whether a given point is inside the convex hull") and Section 1 (queries for the extreme point in a given direction, the tangents through a given point, whether a point is inside the hull, and the edges of the hull intersected by a given line).
- R. Jacob, *Dynamic Planar Convex Hull*, PhD dissertation, University of Aarhus, BRICS Dissertation Series DS-02-3, 2002, <https://www.brics.dk/DS/02/3/BRICS-DS-02-3.pdf>: Section 1.2 (extreme-point queries, and the gift-wrapping query, which "consists of a point of the convex hull and asks for the two neighboring points on the convex hull").
- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the four queries, and the note that two extreme-point queries suffice to determine whether a line intersects the hull while a line-stabbing query determines where exactly it does).
