# The separation and optimization problems for a convex body

A **convex body** is a quintuple $(K, n, a_0, r, R)$ with $n \ge 2$, $K$ a convex set in $\mathbb{R}^n$, $a_0 \in K$, $0 < r \le R$ and $S(a_0, r) \subseteq K \subseteq S(a_0, R)$, where $S(a, \rho)$ is the euclidean ball of radius $\rho$ about $a$. For such a $K$ the four algorithmic problems are: the **strong optimization problem**, given $c \in \mathbb{R}^n$, find $x \in K$ maximising $c^{T}x$ over $K$; the **strong separation problem**, given $y \in \mathbb{R}^n$, decide whether $y \in K$ and if not find $c$ with $c^{T}y > \max\{c^{T}x : x \in K\}$; the **weak optimization problem**, given $c \in \mathbb{Q}^n$ and $\varepsilon > 0$, find $y \in \mathbb{Q}^n$ with $d(y, K) \le \varepsilon$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$; and the **weak separation problem**, given $y \in \mathbb{Q}^n$ and $\varepsilon > 0$, either assert $d(y, K) \le \varepsilon$ or find $c \in \mathbb{Q}^n$ with $\lVert c \rVert \ge 1$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$.

The weak forms exist because the maximiser of $c^{T}x$ over $K$ may be irrational, so the strong problems have no finite output in general; the ball condition makes $K$ bounded with an explicit bound and full-dimensional with an explicit interior ball. Which of the problems is easy depends on how $K$ is presented, not on $K$ alone: for $K$ given by linear inequalities separation is immediate and optimization is linear programming, while for $K$ given as the convex hull of finitely many points optimization is immediate and separation is essentially linear programming.

## Depends on

- [Well-described polyhedra and separation/optimization oracles](well-described-polyhedra-and-oracles.md)

## Proof depends on

This is a definition.

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository, whose pagination is used: §1, pp. 171-172, the problems (1), (2), (5), (6) and the convex body (7).
