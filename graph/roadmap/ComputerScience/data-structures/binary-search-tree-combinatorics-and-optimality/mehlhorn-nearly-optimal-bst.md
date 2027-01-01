# Mehlhorn: nearly optimal binary search trees

Mehlhorn showed that weight-balanced binary search trees, built by the midpoint bisection rule below, have expected search cost at most the entropy plus two comparisons, while every search tree costs at least the entropy divided by $\log_2 3$.

**Theorem (Mehlhorn, 1975).** Let keys $k_1 < \cdots < k_n$ be accessed with probabilities $p_1, \dots, p_n$, and unsuccessful searches ending in the gaps $(k_j, k_{j+1})$ occur with probabilities $q_0, \dots, q_n$, with $\sum_i p_i + \sum_j q_j = 1$. Let $H$ be the Shannon entropy (base $2$) of the distribution $(p_1, \dots, p_n, q_0, \dots, q_n)$, and let the cost of a binary search tree be its expected number of comparisons, i.e. its weighted path length. Then every binary search tree has cost at least $H/\log_2 3$, and the tree built by the bisection (weight-balancing) rule, bisecting the unit interval of ordered outcome masses and using the adjacent key at a split between a key and a gap, as detailed below, has cost at most $H + 2$.

## Expansion

A search tree defines a ternary prefix-free code for the keys and gaps (outcomes less than, equal to, greater than at each node), so the noiseless coding theorem gives the lower bound $H/\log_2 3$. For the upper bound, arrange the alternating gaps and keys as consecutive intervals of their probability masses. Bisect the unit interval recursively, routing each outcome by its midpoint (ties go right). Skip splits that separate no midpoints. Every nontrivial split is between a key and a gap in the ordered list of remaining outcomes: compare with that key and recurse on the strict sides, omitting the key itself. This also specifies a comparison when the dividing point lies in a heavy gap. A midpoint of mass $r>0$ is isolated after at most $\lceil\log_2(1/r)\rceil+1$ bisections, since its dyadic cell then has length at most $r/2$. Removing keys and skipping empty splits cannot increase this depth. Average over outcomes for $H+2$; zero weights follow by taking positive approximations and using finiteness of the set of tree shapes.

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
