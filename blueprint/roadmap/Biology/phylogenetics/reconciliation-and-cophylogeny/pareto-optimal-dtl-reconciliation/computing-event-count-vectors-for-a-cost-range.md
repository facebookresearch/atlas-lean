# Computing event count vectors for a cost range

This page concerns DTL reconciliations of a gene tree with a dated species tree. It asks how to compute the event count vectors of all reconciliations that are parsimonious for some cost vector whose cost ratios lie in a given range, and how much time and space this computation needs.

Let $G$ be a gene tree, $S$ a dated species tree and $S'$ its subdivision. For a tree $T$, $V(T)$ is its set of nodes, so $|V(S)|$ and $|V(G)|$ are the numbers of nodes of $S$ and $G$. A reconciliation $\alpha$ of $G$ with $S'$ (built from speciation, duplication, transfer, speciation-loss, transfer-loss and no-event steps) has an **event count vector** $v(\alpha) = (d, t, l) \in \mathbb{N}^3$ counting its duplications, transfers and losses. Order vectors componentwise, with $v < v'$ meaning $v \le v'$ and $v \ne v'$.

For a cost vector $c = (\delta, \tau, \lambda)$ of strictly positive reals, where $\delta$, $\tau$ and $\lambda$ are the costs of a duplication, a transfer and a loss, $\operatorname{cost}(\alpha, c) = v(\alpha) \cdot c$ (the dot product). $\alpha$ is **parsimonious** for $c$ if no reconciliation has strictly smaller cost. The ratio vector of $c$ is $r(c) = (\lambda/\tau, \delta/\tau, \lambda/\delta)$. For two vectors $r_m$ and $r_M$, the box $[r_m, r_M]$ is the set of ratio vectors $r$ with $r_m \le r \le r_M$ componentwise.

**Theorem.** The event count vectors of all reconciliations of $G$ with $S'$ parsimonious for some cost vector $c$ whose ratio vector $r(c)$ lies in a given box $[r_m, r_M]$ (componentwise $r_m \le r(c) \le r_M$) can be computed by dynamic programming over pairs (gene node, species node) in $O(|V(S)|^2 |V(G)|^5)$ time and $O(|V(S)|^2 |V(G)|^3)$ space.

## Expansion

The dynamic program carries, for every mapping $(u,x)$ of a gene node $u$ to a species node $x$, the list of non-dominated vectors, combining children's lists with vector addition.

## Sources

- T.-H. To, E. Jacox, V. Ranwez and C. Scornavacca, *A fast method for calculating reliable event supports in tree reconciliations via Pareto optimality*, BMC Bioinformatics 16 (2015), 384, Theorem 1. <https://doi.org/10.1186/s12859-015-0803-x> (PMCID: PMC4647304)
