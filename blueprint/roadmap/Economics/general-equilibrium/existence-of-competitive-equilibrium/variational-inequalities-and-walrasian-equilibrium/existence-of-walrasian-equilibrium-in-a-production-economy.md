# Existence of Walrasian equilibrium in a production economy

Take a [production economy](production-economy-and-walrasian-equilibrium.md) satisfying:

1. each consumption set $X_i$ is a nonempty closed convex subset of $\mathbb{R}^K_+$;
2. each utility $u_i$ is concave and upper semicontinuous on $X_i$ and finite on the interior of $X_i$, possibly $-\infty$ on the boundary;
3. if $x_i \in X_i$ and $x'_i \ge x_i$, then $x'_i \in X_i$ and $u_i(x'_i) \ge u_i(x_i)$, and $u_i$ attains no maximum on $X_i$;
4. each production set $Y_j$ is a nonempty closed convex subset of $\mathbb{R}^K$;
5. there is a price vector $\hat p$ with every coordinate positive such that, for every producer $j$, the set of maximizers of $\hat p \cdot y_j$ over $Y_j$ is nonempty and bounded;
6. strong survivability: for each $i$ there are $\hat x_i \in X_i$ and $\hat y_{ij} \in Y_j$ with $\hat x_i < e_i + \sum_j \theta_{ij}\hat y_{ij}$ in every coordinate.

**Theorem.** The economy has a Walrasian equilibrium.

## Depends on

- [Production economy and Walrasian equilibrium](production-economy-and-walrasian-equilibrium.md)

## Proof depends on

- [The production economy is bounded](the-production-economy-is-bounded.md)
- [Strong survivability gives strict feasibility](strong-survivability-gives-strict-feasibility.md)
- [Solvability of bounded functional variational inequalities](solvability-of-bounded-functional-variational-inequalities.md)

## Proof sketch

A proof must:

- introduce multipliers $\lambda_i$ for the budget constraints and show that, under strong survivability, an *enhanced* equilibrium (prices, allocations and multipliers satisfying the optimality conditions of every agent with the budget constraints in Lagrangian form) is a Walrasian equilibrium;
- write the enhanced equilibrium conditions as a variational inequality of functional type $-F(v) \in \partial f(v)$, with $f$ built from the negatives of the utilities and the indicators of the consumption and production sets;
- truncate the consumption and production sets and the multipliers by explicit bounds, using that [the production economy is bounded](the-production-economy-is-bounded.md) and [strong survivability gives strict feasibility](strong-survivability-gives-strict-feasibility.md), so that the effective domain of the truncated $f$ is bounded;
- solve the truncated variational inequality by [solvability of bounded functional variational inequalities](solvability-of-bounded-functional-variational-inequalities.md), and show that the truncation bounds are not active at the solution, so that it solves the untruncated system.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 4, Assumptions (A1)–(A6), Section 5, Theorem 3, and Sections 6–7 (Theorems 5, 6, 8 and 9 and Propositions 5–6), which prove it. Locators are to the published article, read from the copy on the second author's university page, pages 40–49.
