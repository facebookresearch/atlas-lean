# Linear Fisher market

Let $B$ index buyers and $G$ divisible goods. A linear Fisher market assigns each buyer $i \in B$ a real budget $e_i > 0$ and each pair $(i,j) \in B \times G$ a real utility rate $u_{ij} \ge 0$. Every buyer values some good ($\forall i\,\exists j,\ u_{ij} > 0$), and every good is valued by some buyer ($\forall j\,\exists i,\ u_{ij} > 0$). Thus either both sets are empty or neither is.

The data make sense for arbitrary index sets. In the [equilibrium model](market-equilibrium.md), both sets are finite, each good has [unit supply](feasible-allocation.md), and buyer $i$ values a nonnegative bundle $y \in \mathbb{R}^G$ at $u_i(y) = \sum_{j \in G} u_{ij} y_j$.
