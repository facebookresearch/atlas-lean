# Three equilibrium conditions for a linear Fisher market

Consider a [linear Fisher market](linear-fisher-market.md) with finite sets of buyers $B$ and goods $G$, budgets $e_i$ and utility rates $u_{ij}$. Prices $p \in \mathbb{R}^G$ and an allocation $x \in \mathbb{R}^{B \times G}$ satisfy the three equilibrium conditions if prices are nonnegative, $x$ is [feasible](feasible-allocation.md), and:

1. Every good $j$ with $p_j > 0$ is fully sold: $\sum_{i \in B} x_{ij} = 1$.
2. Whenever buyer $i$ receives a positive quantity $x_{ij}$ of good $j$, every good $k \in G$ satisfies $u_{ik} p_j \le u_{ij} p_k$.
3. Every buyer $i$ spends exactly the budget: $\sum_{j \in G} p_j x_{ij} = e_i$.

Condition 2 uses no division, even at zero prices. For positive prices it says that each good received maximizes the buyer's utility per unit of money, $u_{ij}/p_j$. If $B$ and $G$ are both empty, all conditions are vacuous.
