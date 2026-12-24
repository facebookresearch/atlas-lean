# Feasible allocation of unit supplies

Let $B$ be a finite set of buyers and $G$ a finite set of divisible goods, each with one unit available. An allocation $x \in \mathbb{R}^{B \times G}$ gives buyer $i$ the quantity $x_{ij}$ of good $j$. It is *feasible* if $x_{ij} \ge 0$ for all $i,j$ and no good is oversold:

$$
\sum_{i \in B} x_{ij} \le 1 \qquad (j \in G).
$$

The [equilibrium model](market-equilibrium.md) uses finite sets of both buyers and goods. Feasibility alone requires only $B$ to be finite: the sum runs over buyers separately for each good. With no buyers each sum is zero; with no goods there are no constraints.
