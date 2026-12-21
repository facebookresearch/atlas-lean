# The two definitions of equilibrium agree for positive prices

Consider a [linear Fisher market](linear-model/linear-fisher-market.md) with finite sets of buyers $B$ and goods $G$, budgets $e_i$ and utility rates $u_{ij}$. Let $p \in \mathbb{R}^G$ satisfy $p_j > 0$ for every $j \in G$, and let $x \in \mathbb{R}^{B \times G}$.

Then $(p,x)$ is an [equilibrium](linear-model/market-equilibrium.md) if and only if it satisfies the [three equilibrium conditions](linear-model/equilibrium-conditions.md): $x$ is [feasible](linear-model/feasible-allocation.md), every good is fully sold, each buyer $i$ receives only goods $j$ maximizing $u_{ij}/p_j$, and each buyer $i$ spends exactly $e_i$. If both sets are empty, both sides hold vacuously.
