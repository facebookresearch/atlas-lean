# Mehlhorn: nearly optimal binary search trees

Mehlhorn showed that weight-balanced binary search trees, built by choosing as root the key that best splits the access probability, have expected search cost within an additive constant of the entropy, while every search tree costs at least the entropy divided by $\log_2 3$.

**Theorem (Mehlhorn, 1975).** Let keys $k_1 < \cdots < k_n$ be accessed with probabilities $p_1, \dots, p_n$, and unsuccessful searches ending in the gaps $(k_j, k_{j+1})$ occur with probabilities $q_0, \dots, q_n$, with $\sum_i p_i + \sum_j q_j = 1$. Let $H$ be the Shannon entropy (base $2$) of the distribution $(p_1, \dots, p_n, q_0, \dots, q_n)$, and let the cost of a binary search tree be its expected number of comparisons, i.e. its weighted path length. Then every binary search tree has cost at least $H/\log_2 3$, and the tree built by the bisection (weight-balancing) rule, choosing as root the key at which the cumulative weight crosses one half and recursing, has cost at most $H + 2$.

## Expansion

A search tree defines a ternary prefix-free code for the keys and gaps (outcomes less than, equal to, greater than at each node), so the noiseless coding theorem gives the lower bound $H/\log_2 3$. For the upper bound, each step of the bisection rule at least halves the probability mass of the subtree containing a given key or gap, apart from the mass of the splitting key itself; this bounds the depth of an item of probability $r$ by $\log_2(1/r)$ plus a constant, and Mehlhorn's accounting of the constants, summed over all items, gives $H + 2$.

Key unstated prerequisites needed before this node is ready for formalization:

- Binary search trees, weighted path length and optimal binary search trees.
- Shannon entropy and the noiseless coding theorem for ternary codes.
- Depth bounds for weight-balanced trees.

## Depends on

- [Shannon entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Shannon entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Sources

- K. Mehlhorn, “Nearly optimal binary search trees”, *Acta Informatica* 5(4) (1975), 287–295, [doi:10.1007/bf00264563](https://doi.org/10.1007/bf00264563) (main theorem, stated in the introduction).
