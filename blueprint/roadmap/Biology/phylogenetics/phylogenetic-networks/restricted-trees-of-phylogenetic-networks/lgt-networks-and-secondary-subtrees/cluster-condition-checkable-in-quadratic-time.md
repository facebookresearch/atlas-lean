# Cluster condition checkable in quadratic time

This page concerns the cost of testing whether two phylogenetic trees on the same labels satisfy the condition on clusters that recognizes the pairs of trees arising from a single lateral transfer in a restricted LGT network.

A *phylogenetic tree* on a label set $S$ is a rooted tree without elementary nodes (nodes of out-degree 1) whose leaves are bijectively labelled by $S$. The *cluster* of a node is the set of labels of the leaves below it. The *principal-secondary condition on clusters* is a condition on a pair $(T,T')$ of phylogenetic trees on $S$ made of six parts, (a) to (f), stated through the clusters of $T$ and $T'$: part (a) concerns the symmetric difference of the sets of clusters of the two trees, arranged in chains, and parts (b) to (f) ask whether certain sets are clusters of the trees or subsets of some specific sets of leaves. Write $n = |S|$ for the number of labels.

**Proposition.** For phylogenetic trees $T, T'$ on $S$, whether $T$ and $T'$ satisfy the principal-secondary condition on clusters can be checked in $O(n^2)$ time for $n = |S|$.

## Depends on

- [Cluster characterization of one-transfer pairs](cluster-characterization-of-one-transfer-pairs.md)

## Proof depends on

None.

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, remark following Proposition 6, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
