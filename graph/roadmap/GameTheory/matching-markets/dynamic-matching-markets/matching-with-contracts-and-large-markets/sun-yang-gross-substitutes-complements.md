# Sun-Yang gross substitutes and complements

A Walrasian equilibrium exists in a market for indivisible goods when the goods split into two groups that are substitutes within each group and complements across the groups.

**Setting.** Let $N$ be a finite set of indivisible items, partitioned as $N=S_1\cup S_2$ with $S_1\cap S_2=\emptyset$ (either part may be empty), and $I$ a finite nonempty set of agents. Agent $i$ has a weakly increasing valuation $u_i:2^N\to\mathbb{R}$ with $u_i(\emptyset)=0$, quasilinear utility, and enough money to pay any relevant price. At $p\in\mathbb{R}^N$ the demand set is $D_i(p)=\arg\max_{A\subseteq N}\big(u_i(A)-\sum_{k\in A}p_k\big)$, and $e^k$ is the $k$-th unit vector.

**Definition (Gross substitutes and complements).** The valuation $u_i$ satisfies GSC with respect to $(S_1,S_2)$ if for every $p$, every $A\in D_i(p)$, every $j\in\{1,2\}$, every $k\in S_j$ and every $\delta>0$ there is $B\in D_i(p+\delta e^k)$ with

$$
(A\cap S_j)\setminus\{k\}\subseteq B\quad\text{and}\quad B\cap S_{3-j}\subseteq A\cap S_{3-j}.
$$

**Theorem (Sun and Yang 2006).** If every agent's valuation satisfies GSC with respect to the same partition $(S_1,S_2)$, then there are prices $p\in\mathbb{R}^N_{\ge0}$ and pairwise disjoint bundles $(A_i)_{i\in I}$ with $A_i\in D_i(p)$ for every $i$ and $p_k=0$ for every item $k$ not in any $A_i$.

With $S_2=\emptyset$, GSC is gross substitutes for single-price increases, and the theorem recovers Kelso-Crawford existence.

## Expansion

- A Walrasian equilibrium exists iff the linear relaxation of the efficient-allocation integer program has an integral optimal solution; equilibrium prices are optimal dual variables.
- Treat items of $S_2$ as negative quantities; under this sign change GSC becomes a substitutes condition on the transformed bundle space.
- Show that transformed demand sets are discretely convex, forcing integrality of the relaxation, and map the dual solution back to nonnegative item prices.

## Depends on

- [Gross substitutes valuation](../../../mechanism-design/combinatorial-auctions/gross-substitutes-valuation.md)

## Proof depends on

None.

## Sources

- [Sun and Yang, Equilibria and Indivisibilities: Gross Substitutes and Complements, Econometrica 74 (2006), 1385-1402](https://doi.org/10.1111/j.1468-0262.2006.00708.x)
