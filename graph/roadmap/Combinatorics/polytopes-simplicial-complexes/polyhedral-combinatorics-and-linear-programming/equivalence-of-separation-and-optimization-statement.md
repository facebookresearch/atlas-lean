# Equivalence of separation and optimization for well-described polyhedra

For well-described rational polyhedra, strong optimization is solvable in oracle-polynomial time given a strong separation oracle, and conversely strong separation is solvable in oracle-polynomial time given a strong optimization oracle.

A **convex body** is a quintuple $(K, n, a_0, r, R)$ with $n \ge 2$, $K$ a convex set in $\mathbb{R}^n$, $a_0 \in K$, $0 < r \le R$ and $S(a_0, r) \subseteq K \subseteq S(a_0, R)$, where $S(a, \rho)$ is the euclidean ball of radius $\rho$ about $a$. For such a $K$ the four algorithmic problems are: the **strong optimization problem**, given $c \in \mathbb{R}^n$, find $x \in K$ maximising $c^{T}x$ over $K$; the **strong separation problem**, given $y \in \mathbb{R}^n$, decide whether $y \in K$ and if not find $c$ with $c^{T}y > \max\{c^{T}x : x \in K\}$; the **weak optimization problem**, given $c \in \mathbb{Q}^n$ and $\varepsilon > 0$, find $y \in \mathbb{Q}^n$ with $d(y, K) \le \varepsilon$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$; and the **weak separation problem**, given $y \in \mathbb{Q}^n$ and $\varepsilon > 0$, either assert $d(y, K) \le \varepsilon$ or find $c \in \mathbb{Q}^n$ with $\lVert c \rVert \ge 1$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$.

The equivalence itself is a statement about classes of convex bodies: a polynomial algorithm for separation exists exactly when one for optimization does. For rational polytopes the weak solutions it produces can be rounded to strong ones, in time polynomial in the dimension, in the logarithm of the bound on the data and in the logarithm of the size of the given vector.

## Depends on

- [The separation and optimization problems for a convex body](separation-and-optimization-problems.md)
- [Well-described polyhedra and separation/optimization oracles](well-described-polyhedra-and-oracles.md)

## Proof depends on

- [Separation and optimization are polynomially equivalent for convex bodies](separation-optimization-equivalence-for-convex-bodies.md)
- [Strong separation and optimization for a solvable class of rational polytopes](strong-problems-for-rational-polytopes.md)

## Expansion

The formulation above, with a well-described polyhedron $(P; n, \varphi)$ of facet complexity at most $\varphi$, is the book's; the pages here verify the 1981 paper's formulation instead, in which a rational polytope is given as $(P; n, a_0, T)$ and the bounds are polynomial in $n$, $\log T$ and $\log S$. Anyone with access to the book should check Theorem (6.4.9) against this and record the translation between $\varphi$ and $T$, and add the oracle-polynomial statement in the book's terms.

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository, whose pagination is used: Theorem (3.1), p. 179, and Theorem (3.8), p. 185.
- M. Grotschel, L. Lovasz and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 2nd corrected ed., Springer, 1993, §6.4, Theorem (6.4.9), <https://doi.org/10.1007/978-3-642-78240-4>. (Not consulted: no readable copy was reachable, so the book's well-described-polyhedron formulation and its numbering are not checked here.)
