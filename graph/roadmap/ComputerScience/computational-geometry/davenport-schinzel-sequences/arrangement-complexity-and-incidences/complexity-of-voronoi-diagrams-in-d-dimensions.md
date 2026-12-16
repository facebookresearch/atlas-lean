# Complexity of Voronoi diagrams in d dimensions

The Euclidean Voronoi diagram of n points in fixed dimension d has at most order n to the ceiling of d over two faces, and some n-point sets attain this order.

**Theorem (Klee, 1980).** Let $d \ge 2$ be fixed and let $P$ be a set of $n \ge 1$ distinct points (sites) in $\mathbb{R}^d$. For $x \in \mathbb{R}^d$ let $N(x) \subseteq P$ be the set of sites nearest to $x$. For each nonempty $Q \subseteq P$ the set $V(Q) = \{x : N(x) = Q\}$ is convex, and the *faces* of the Voronoi diagram are the nonempty sets $V(Q)$. There are constants $C_d, c_d > 0$ such that the number of faces is at most $C_d\, n^{\lceil d/2 \rceil}$ for every such $P$, and for every $n \ge 1$ some set of $n$ points in $\mathbb{R}^d$ has at least $c_d\, n^{\lceil d/2 \rceil}$ faces.

## Expansion

*Upper bound.* Since $|x - p|^2 = |x|^2 - (2\langle p, x \rangle - |p|^2)$, the nearest sites of $x$ are the maximizers of the affine functions $g_p(x) = 2\langle p, x \rangle - |p|^2$. The nonempty sets $V(Q)$ are therefore the vertical projections of the relative interiors of the proper faces of the polyhedron $\{(x, z) \in \mathbb{R}^{d+1} : z \ge g_p(x) \text{ for all } p \in P\}$, which has at most $n$ facets. Intersecting it with a large box that meets every face gives a $(d+1)$-polytope with at most $n + 2d + 2$ facets and at least as many faces. By the upper bound theorem applied to the polar polytope, this is $O(n^{\lfloor (d+1)/2 \rfloor}) = O(n^{\lceil d/2 \rceil})$.

*Lower bound (one explicit construction; no neighbourliness of lifted point sets is assumed).* Let $k = \lceil d/2 \rceil$, let $u_1, \dots, u_k$ be orthonormal, and choose $c_k = 0$ and orthonormal $c_1, \dots, c_{k-1}$ in $\{u_1, \dots, u_k\}^\perp$, which has dimension $d - k \ge k - 1$. Place $m_j \ge \lfloor n/k \rfloor$ sites $t u_j + c_j$, $t = 1, \dots, m_j$, on the $j$-th line, with $\sum_j m_j = n$. For integers $1 \le t_j < m_j$ put $s_j = t_j + \tfrac12$ and $x = \sum_j s_j u_j + y$, where $y \in \operatorname{span}(c_1, \dots, c_{k-1})$ solves $\langle y, c_j \rangle = (1 - s_j^2 + s_k^2)/2$ for $j < k$. Then the squared distance from $x$ to the site $t u_j + c_j$ equals $\sum_i s_i^2 + |y|^2 - s_k^2 + (s_j - t)^2$. So $N(x)$ consists exactly of the $2k$ sites with $t \in \{t_j, t_j + 1\}$, $j = 1, \dots, k$, and distinct tuples $(t_1, \dots, t_k)$ give distinct faces. This yields at least $\prod_j (m_j - 1) \ge (\lfloor n/k \rfloor - 1)^k$ faces, which is at least $(n/4k)^k$ for $n \ge 4k$; smaller $n$ are covered by taking $c_d$ small.

Key unstated prerequisites needed before this node is ready for formalization:

- The lifting map: Voronoi faces are projections of faces of the upper envelope of the tangent hyperplanes $z = g_p(x)$
- The upper bound theorem for polytopes, in its dual form for polytopes with a given number of facets
- Elementary distance computations for sites on pairwise orthogonal lines (the explicit lower-bound configuration)

## Depends on

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md)
- [Upper bound theorem (McMullen)](../../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)

## Proof depends on

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md)
- [Upper bound theorem (McMullen)](../../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)
- [Voronoi diagram as a projected upper envelope](../../voronoi-diagrams/voronoi-diagram-as-a-projected-upper-envelope.md)

## Sources

- V. Klee, "On the complexity of d-dimensional Voronoi diagrams", *Archiv der Mathematik* 34 (1980), 75–80, [https://doi.org/10.1007/bf01224932](https://doi.org/10.1007/bf01224932) (main theorem).
