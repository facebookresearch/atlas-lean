# Strong separation and optimization for a solvable class of rational polytopes

Let $\mathcal{K}$ be a solvable class of rational polytopes. A **rational polytope** here is a quadruple $(P; n, a_0, T)$ in which $P \subseteq \mathbb{R}^n$ is a full-dimensional polytope, $a_0 \in \operatorname{Int} P$, and every component of $a_0$ and of every vertex of $P$ is rational with numerator and denominator at most $T$ in absolute value; such a polytope satisfies the ball condition with $R = 2nT$ and $r = (2T)^{-n^2-n}$. Then both the **strong** optimization problem and the **strong** separation problem are solvable for $\mathcal{K}$ and rational $c$, respectively $y$, in time polynomial in $n$, $\log T$, $\log S$ and the encoding length of $P$, where $S$ is the largest absolute value of a numerator or denominator occurring in the given $c$, respectively $y$.

Two consequences come with it. Given $(P; n, a_0, T)$ in the class and a rational vector $y \in P$, one can find vertices $x_0, x_1, \dots, x_n$ of $P$ and coefficients $\lambda_0, \dots, \lambda_n \ge 0$ with $\sum_i \lambda_i = 1$ and $\sum_i \lambda_i x_i = y$, in time polynomial in $n$, $\log T$, $\log S$ and the encoding length of $P$. And given $c \in \mathbb{Q}^n$ an algorithm with the same time bound finds facet inequalities $a_i^{T}x \le b_i$, $i = 1, \dots, n$, and rationals $\lambda_i \ge 0$ with $\sum_i \lambda_i a_i = c$ and $\sum_i \lambda_i b_i = \max\{c^{T}x : x \in P\}$.

## Depends on

- [The separation and optimization problems for a convex body](separation-and-optimization-problems.md), for the problems and the ball data.
- [Separation and optimization are polynomially equivalent for convex bodies](separation-optimization-equivalence-for-convex-bodies.md), which defines a solvable class.

## Proof depends on

The proof is not broken down here.

## Expansion

Record separately the rounding that turns a weak solution into a strong one for rational polytopes, which is where the bound in $\log T$ and $\log S$ comes from, and the two consequences: the vertex decomposition, proved by walking along faces of decreasing dimension, and the dual facet solution, obtained by applying the same machinery to the polar class.

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository; locators are the journal's printed pagination: Theorem (3.8), §3, p. 180, with the rational polytope and Theorem (3.6) on p. 180, and Theorems (3.9) and (3.10), both p. 182, for the vertex decomposition and the dual facets.
