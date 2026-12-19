# The production economy is bounded

Take a [production economy](production-economy-and-walrasian-equilibrium.md) such that:

- each consumption set $X_i$ is a nonempty closed convex subset of $\mathbb{R}^K_+$;
- each production set $Y_j$ is a nonempty closed convex subset of $\mathbb{R}^K$;
- there is a price vector $\hat p$ with every coordinate positive such that, for every producer $j$, the set of maximizers of $\hat p \cdot y_j$ over $Y_j$ is nonempty and bounded.

**Theorem.** The economy is bounded.

## Depends on

- [Production economy and Walrasian equilibrium](production-economy-and-walrasian-equilibrium.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- note that the set $A$ of feasible allocations is closed and convex, and that a nonempty closed convex set is bounded exactly when its recession cone is $\{0\}$;
- show that the recession cone of $A$ consists of the $(x^\infty_i, y^\infty_j)$ with $x^\infty_i$ in the recession cone of $X_i$, $y^\infty_j$ in the recession cone of $Y_j$ and $\sum_i x^\infty_i \le \sum_j y^\infty_j$;
- use $X_i \subseteq \mathbb{R}^K_+$ to get $x^\infty_i \ge 0$, hence $\sum_j y^\infty_j \ge 0$ and $\sum_j \hat p \cdot y^\infty_j \ge 0$;
- show that $\hat p \cdot y^\infty_j < 0$ for every nonzero $y^\infty_j$, since otherwise the maximizers of $\hat p \cdot y_j$ over $Y_j$ would be empty or unbounded, and conclude that every $y^\infty_j$ and then every $x^\infty_i$ is $0$.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 4, Assumptions (A1), (A4) and (A5), and Section 5, Theorem 2 with its proof. Locators are to the published article, read from the copy on the second author's university page, pages 40 and 42.
