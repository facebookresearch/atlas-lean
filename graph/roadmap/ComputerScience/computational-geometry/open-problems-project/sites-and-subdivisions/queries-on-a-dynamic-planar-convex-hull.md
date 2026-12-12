# Queries on a dynamic planar convex hull

A *dynamic planar convex hull* data structure maintains a finite set $S$ of points of $\mathbb{R}^2$ under insertions and deletions of points, and answers queries about the [convex hull](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md) $\operatorname{conv}(S)$ of the current set; $n$ denotes the current number of points. The four kinds of query are:

- an *extreme-point query* takes a direction $u$ and returns a vertex of $\operatorname{conv}(S)$ that is extreme in direction $u$, one at which $x \mapsto \langle u, x \rangle$ attains its maximum over $\operatorname{conv}(S)$;
- a *tangent query* takes a point $q$ and determines whether $q$ is interior to $\operatorname{conv}(S)$, and if not, returns the two tangent lines of $\operatorname{conv}(S)$ through $q$;
- a *gift-wrapping query* takes a vertex of $\operatorname{conv}(S)$ and returns the two vertices of $\operatorname{conv}(S)$ adjacent to it;
- a *line-stabbing query* takes a line $\ell$ and returns the two edges of $\operatorname{conv}(S)$, if any, that $\ell$ intersects.

Deciding whether a line intersects $\operatorname{conv}(S)$ is weaker than a line-stabbing query: two extreme-point queries decide it, while a line-stabbing query also locates the edges the line hits.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Related topics

- [Tangents from an external point to a convex polygon](../../convex-hull-algorithms/tangents-from-an-external-point-to-a-convex-polygon.md): the tangent lines from a point outside a static convex polygon.

## Sources

- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the four queries, and the note that two extreme-point queries suffice to determine whether a line intersects the hull while a line-stabbing query determines where exactly it does).
