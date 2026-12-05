# Edmonds–Johnson T-join polytope theorem

The dominant of the $T$-join polytope is completely determined by nonnegativity and the $T$-cut inequalities $x(\delta(U)) \ge 1$, and the $T$-join polytope itself is described by $0 \le x \le 1$ together with the parity cut inequalities $x(F) - x(\delta(U) \setminus F) \le |F| - 1$ for odd $|U \cap T| + |F|$.

Let $G = (V, E)$ be a finite undirected graph and let $T \subseteq V$ have even intersection with every connected component of $G$. Let $P_T(G) \subseteq \mathbb{R}^E$ be the convex hull of incidence vectors $\chi^J$ of all $T$-joins $J \subseteq E$.

1. (**$T$-join dominant**) The dominant $P_T(G) + \mathbb{R}_{\ge 0}^E$ equals

$$
\bigl\{ x \in \mathbb{R}_{\ge 0}^E : x(\delta(U)) \ge 1 \text{ for every } T\text{-cut } \delta(U) \bigr\}.
$$

2. (**$T$-join polytope**) The polytope $P_T(G)$ equals the set of all $x \in [0, 1]^E$ satisfying

$$
x(F) - x(\delta(U) \setminus F) \le |F| - 1
$$

for all $U \subseteq V$ and $F \subseteq \delta(U)$ such that $|U \cap T| + |F|$ is odd.

Notice that for $w \ge 0$, minimizing $w^\top x$ over the $T$-join dominant is equivalent to finding a minimum-weight $T$-join; for general real weights $w \in \mathbb{R}^E$, flipping the signs of negative-weight edges $E_- = \{ e : w_e < 0 \}$ replaces $T$ by $T \triangle \operatorname{Odd}(E_-)$ and reduces the $T$-join polytope directly to the nonnegative-weight dominant.

## Proof idea

First deduce (2) from (1): for any real objective $c \in \mathbb{R}^E$, let $E_- = \{ e \in E : c_e < 0 \}$ and substitute $x'_e = 1 - x_e$ on $E_-$ and $x'_e = x_e$ on $E \setminus E_-$. Under this bijection between $T$-joins and $(T \triangle \operatorname{Odd}(E_-))$-joins, minimizing $c^\top x$ over $P_T(G)$ becomes minimizing $|c|^\top x'$ over the dominant of $(T \triangle \operatorname{Odd}(E_-))$-joins, and pulling back the $T'$-cut inequalities $x'(\delta(U)) \ge 1$ yields exactly $x(F) - x(\delta(U) \setminus F) \le |F| - 1$ with $F = \delta(U) \cap E_-$. For (1), reduce a minimum-weight $T$-join for $w \ge 0$ to a minimum-weight perfect matching in an auxiliary graph (replacing each edge by a gadget or splitting vertices) and project Edmonds' perfect matching polytope theorem onto $\mathbb{R}^E$.

## Depends on

- [T-joins and T-cuts](t-join-and-t-cut.md)

## Proof depends on

- [T-joins and T-cuts](t-join-and-t-cut.md)
- [Edmonds' perfect matching polytope theorem](../matching-polytope/perfect-matching-polytope-eq.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-programming/strong-linear-programming-duality.md)

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, Theorem 3.2, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.2, Theorems 29.1 and 29.2, <https://link.springer.com/book/9783540443896>
