# Gluck Generic Rigidity of Triangulated Spheres

Every generic bar-joint realization in $\mathbb{R}^3$ of the edge graph of a triangulated 2-sphere is infinitesimally rigid, and by Euler's formula such a graph has exactly $3n-6$ edges, so these frameworks are isostatic.

Let $K$ be a finite simplicial complex homeomorphic to the 2-sphere, with $n\ge 4$ vertices, and let $G=(V,E)$ be its 1-skeleton. A placement $p:V\to\mathbb{R}^3$ is generic if its $3n$ coordinates are algebraically independent over $\mathbb{Q}$. The bar-joint framework $(G,p)$ is infinitesimally rigid if every $q:V\to\mathbb{R}^3$ with $(p(u)-p(v))\cdot(q(u)-q(v))=0$ for all $uv\in E$ is a trivial motion $q(v)=Ap(v)+t$ with $A$ skew-symmetric, and isostatic if it is infinitesimally rigid and admits no nonzero self-stress.

**Theorem.** For every generic $p$, the framework $(G,p)$ is infinitesimally rigid, hence rigid. Moreover $|E|=3n-6$, and every generic realization of $G$ is isostatic.

## Context

Gluck's theorem shows that almost all triangulated closed surfaces of sphere type are rigid, extending Cauchy and Dehn's rigidity of convex polyhedra to generic positions. Chemically it says that deltahedral cage skeleta, such as those of closo-boranes, form generically isostatic bar networks.

## Depends on

None.

## Proof depends on

- [Maxwell-Calladine Index Theorem for Frameworks](maxwell-calladine-index-theorem.md)
- [Asimow-Roth Theorem on Rigidity of Generic Frameworks](asimow-roth-generic-rigidity.md)

## Expansion

The 1-skeleton of a simplicial 2-sphere with $n\ge 4$ vertices is a maximal planar, hence 3-connected, graph, so by Steinitz's theorem it is the edge graph of a convex polytope all of whose faces are triangles. Dehn's theorem states that the edge framework of a convex simplicial polytope is infinitesimally rigid, so the rigidity matrix of $G$ attains rank $3n-6$ at some placement; since maximal rank is a Zariski-open condition defined over $\mathbb{Q}$, it is attained at every generic placement, and Asimow-Roth gives rigidity. Euler's formula $n-|E|+f=2$ with $2|E|=3f$ gives $|E|=3n-6$, and the Maxwell-Calladine identity with $m=0$ and $3n-|E|-6=0$ forces $s=0$. Needed prerequisites: the topology of simplicial 2-spheres and maximal planarity, Steinitz's theorem, Dehn's infinitesimal rigidity theorem for convex simplicial polytopes, Euler's formula, and Zariski-openness of maximal rank.

## Sources

- [H. Gluck, Almost all simply connected closed surfaces are rigid, in Geometric Topology, Lecture Notes in Mathematics 438, Springer (1975) 225-239](https://doi.org/10.1007/BFb0066118)
