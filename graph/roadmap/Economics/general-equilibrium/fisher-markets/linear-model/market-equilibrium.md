# Equilibrium of a linear Fisher market

Consider a [linear Fisher market](linear-fisher-market.md) with finite sets of buyers $B$ and goods $G$, budgets $e_i$ and utility rates $u_{ij}$. Prices $p \in \mathbb{R}^G$ and an allocation $x \in \mathbb{R}^{B \times G}$ form an *equilibrium* if $p_j \ge 0$ for every good, $x$ is [feasible](feasible-allocation.md), and both of the following hold:

- For each buyer $i$, the bundle $x_i$ is a [utility-maximizing demand](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md). It belongs to the budget set

    $$
    \left\{y \in \mathbb{R}^G : y \ge 0,\ \sum_{j \in G} p_j y_j \le e_i\right\}
    $$

    and maximizes $\sum_{j \in G} u_{ij} y_j$ over that set. The supply constraints apply to the allocation, not to the bundles in this comparison.

- Every good $j$ with $p_j > 0$ is fully sold: $\sum_{i \in B} x_{ij} = 1$.

If both sets are empty, the empty prices and allocation form an equilibrium.
