# Strong separation and optimization for a solvable class of rational polytopes

A **convex body** is a quintuple $(K, n, a_0, r, R)$ with $n \ge 2$, $K$ a convex set in $\mathbb{R}^n$, $a_0 \in K$, $0 < r \le R$ and $S(a_0, r) \subseteq K \subseteq S(a_0, R)$, where $S(a, \rho)$ is the euclidean ball of radius $\rho$ about $a$. For such a $K$ the four algorithmic problems are: the **strong optimization problem**, given $c \in \mathbb{R}^n$, find $x \in K$ maximising $c^{T}x$ over $K$; the **strong separation problem**, given $y \in \mathbb{R}^n$, decide whether $y \in K$ and if not find $c$ with $c^{T}y > \max\{c^{T}x : x \in K\}$; the **weak optimization problem**, given $c \in \mathbb{Q}^n$ and $\varepsilon > 0$, find $y \in \mathbb{Q}^n$ with $d(y, K) \le \varepsilon$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$; and the **weak separation problem**, given $y \in \mathbb{Q}^n$ and $\varepsilon > 0$, either assert $d(y, K) \le \varepsilon$ or find $c \in \mathbb{Q}^n$ with $\lVert c \rVert \ge 1$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$.

Let $\mathcal{K}$ be a solvable class of rational polytopes, each given as $(P; n, a_0, T)$ with $T$ bounding the numerators and denominators of the data. Then both the **strong** optimization problem and the **strong** separation problem are solvable for $\mathcal{K}$ in time polynomial in $n$, $\log T$ and $\log S$, where $S$ is the largest absolute value of a numerator or denominator occurring in the given $c$, respectively $y$.

Two consequences come with it for a solvable class of rational polytopes: a point $y \in P$ can be written as a convex combination of at most $n+1$ vertices of $P$ in the same polynomial time, and for a given $c$ one can produce facets of $P$ and nonnegative multipliers exhibiting $\max\{c^{T}x : x \in P\}$ as a nonnegative combination of those facet inequalities, which is an optimal dual solution.

## Depends on

- [The separation and optimization problems for a convex body](separation-and-optimization-problems.md)
- [Separation and optimization are polynomially equivalent for convex bodies](separation-optimization-equivalence-for-convex-bodies.md)

## Proof depends on

The proof is not broken down here.

## Expansion

Record separately the rounding that turns a weak solution into a strong one for rational polytopes, which is where the bound in $\log T$ and $\log S$ comes from, and the two consequences: the vertex decomposition, proved by walking along faces of decreasing dimension, and the dual facet solution, obtained by applying the same machinery to the polar class.

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository, whose pagination is used: Theorem (3.8), §3, p. 185, with Theorem (3.9), p. 188, for the vertex decomposition and Theorem (3.10), p. 189, for the dual facets.
