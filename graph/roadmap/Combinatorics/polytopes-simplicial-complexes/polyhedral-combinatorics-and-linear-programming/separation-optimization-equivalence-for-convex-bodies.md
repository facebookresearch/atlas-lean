# Separation and optimization are polynomially equivalent for convex bodies

A **convex body** is a quintuple $(K, n, a_0, r, R)$ with $n \ge 2$, $K$ a convex set in $\mathbb{R}^n$, $a_0 \in K$, $0 < r \le R$ and $S(a_0, r) \subseteq K \subseteq S(a_0, R)$, where $S(a, \rho)$ is the euclidean ball of radius $\rho$ about $a$. For such a $K$ the four algorithmic problems are: the **strong optimization problem**, given $c \in \mathbb{R}^n$, find $x \in K$ maximising $c^{T}x$ over $K$; the **strong separation problem**, given $y \in \mathbb{R}^n$, decide whether $y \in K$ and if not find $c$ with $c^{T}y > \max\{c^{T}x : x \in K\}$; the **weak optimization problem**, given $c \in \mathbb{Q}^n$ and $\varepsilon > 0$, find $y \in \mathbb{Q}^n$ with $d(y, K) \le \varepsilon$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$; and the **weak separation problem**, given $y \in \mathbb{Q}^n$ and $\varepsilon > 0$, either assert $d(y, K) \le \varepsilon$ or find $c \in \mathbb{Q}^n$ with $\lVert c \rVert \ge 1$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$.

Let $\mathcal{K}$ be a class of convex bodies, each with an encoding. There is a polynomial algorithm solving the separation problem for the members of $\mathcal{K}$ if and only if there is a polynomial algorithm solving the optimization problem for them. A class for which either exists is called **solvable**.

## Depends on

- [The separation and optimization problems for a convex body](separation-and-optimization-problems.md)

## Proof depends on

The proof is not broken down here.

## Expansion

The two directions deserve separate pages. From separation to optimization, the ellipsoid method is run with the separation oracle supplying a cutting hyperplane at each step, which is the content of the paper's Chapter 2, pp. 173-178, including the rounding analysis that keeps the ellipsoids rational. From optimization to separation, the argument applies the first direction to the polar body, so the polar of a class and the correspondence between its optimization problem and the original separation problem are what a page must record.

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository, whose pagination is used: Theorem (3.1), §3, p. 179, with its proof on pp. 179-181 and the ellipsoid method of Chapter 2, pp. 173-178.
