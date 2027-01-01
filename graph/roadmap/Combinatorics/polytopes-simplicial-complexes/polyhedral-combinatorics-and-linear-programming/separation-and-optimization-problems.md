# The separation and optimization problems for a convex body

A **convex body** is a quintuple $(K, n, a_0, r, R)$ with $n \ge 2$, $K$ a closed convex set in $\mathbb{R}^n$, $a_0 \in K$, $0 < r \le R$ and $S(a_0, r) \subseteq K \subseteq S(a_0, R)$, where $S(a, \rho)$ is the euclidean ball of radius $\rho$ about $a$. For such a $K$ the four algorithmic problems are: the **strong optimization problem**, given $c \in \mathbb{R}^n$, find $x \in K$ maximising $c^{T}x$ over $K$; the **strong separation problem**, given $y \in \mathbb{R}^n$, decide whether $y \in K$ and if not find $c$ with $c^{T}y > \max\{c^{T}x : x \in K\}$; the **weak optimization problem**, given $c \in \mathbb{Q}^n$ and a rational $\varepsilon > 0$, find $y \in \mathbb{Q}^n$ with $d(y, K) \le \varepsilon$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$; and the **weak separation problem**, given $y \in \mathbb{Q}^n$ and a rational $\varepsilon > 0$, either assert $d(y, K) \le \varepsilon$ or find $c \in \mathbb{Q}^n$ with $\lVert c \rVert \ge 1$ and $c^{T}x \le c^{T}y + \varepsilon$ for all $x \in K$.

The weak forms exist because the maximiser of $c^{T}x$ over $K$ may be irrational, so a rational maximiser need not exist; for separation a rational separator exists for every $y \notin K$, because by compactness a strict separator stays strict under small changes of $c$, but computing one exactly is a separate question. For the unit disc, for example, the maximiser for $c = (1, 1)$ is irrational, while $c = (1, 0)$ separates $y = (2, 0)$. The ball condition makes $K$ bounded with an explicit bound and full-dimensional with an explicit interior ball. Which of the problems is easy depends on how $K$ is presented, not on $K$ alone: for $K$ given by linear inequalities separation is immediate and optimization is linear programming, while for $K$ given as the convex hull of finitely many points optimization is immediate and separation is essentially linear programming.

An algorithm solving one of these problems for a class $\mathcal{K}$ of convex bodies is **polynomial** when its running time is bounded by a polynomial in the length of its input, where the input is the code of a member $K$ of $\mathcal{K}$ together with a rational vector $c$ or $y$. For the weak problems it also contains the rational tolerance $\varepsilon$, and the input length is at least $n + |\log r| + |\log R| + |\log \varepsilon|$; for the strong problems there is no $\varepsilon$, and it is at least $n + |\log r| + |\log R|$.

## Depends on

No page: the definitions are self-contained.

## Proof depends on

This is a definition.

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository; locators are the journal's printed pagination: §1, pp. 171-172: the strong problems (1) and (2) on p. 171, the weak problems (5) and (6), the convex body (7) and the notion of a polynomial algorithm for a class on p. 172.
