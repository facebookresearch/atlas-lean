# Three-dimensional orthogonal point-drawing

Let $G=(V,E)$ be a finite simple graph. A **three-dimensional orthogonal point-drawing** of $G$ consists of an injective placement $p:V\to\mathbb{Z}^3$ and, for each edge $\{u,v\}\in E$, a simple lattice path from $p(u)$ to $p(v)$, regarded up to reversal. Such a path is a finite sequence of distinct points of $\mathbb{Z}^3$ in which successive points differ by a signed unit coordinate vector. Its route is the union of the corresponding closed unit segments in $\mathbb{R}^3$. The routes of distinct edges may intersect only at the placed vertices that are endpoints of both edges. In particular, disjoint edges do not meet, and incident edges cannot cross or overlap away from their shared endpoint.

A **bend** is an interior point where the two successive steps use different coordinate axes. A **link** is a maximal straight run of steps. Every edge route has at least one link, and its bend count is its number of links minus one. Thus an edge route with at most two bends has at most three links, and conversely.

## Ports

The six signed coordinate directions from a placed vertex are its available ports. Two incident edges cannot use the same port: they would share their first unit segment, not just the endpoint. The point-drawing model therefore permits at most six edges incident to a vertex.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)

## Proof depends on

There is no proof prerequisite for the definition.

## Sources

- [The Open Problems Project, problem 46](https://topp.openproblem.net/p46), Statement.
- David R. Wood, [*Optimal three-dimensional orthogonal graph drawing in the general position model*](https://users.monash.edu/~davidwo/papers/Wood-TCS03.pdf), *Theoretical Computer Science* 299 (2003), 151–178, pp. 151–152, DOI 10.1016/S0304-3975(02)00044-0.
