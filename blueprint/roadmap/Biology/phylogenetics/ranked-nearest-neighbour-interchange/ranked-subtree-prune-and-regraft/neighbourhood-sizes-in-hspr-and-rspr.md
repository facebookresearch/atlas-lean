# Neighbourhood sizes in HSPR and RSPR

This page counts the trees that one move reaches from a ranked tree in the HSPR and RSPR graphs, that is, the size of the tree's 1-neighbourhood. Tree inference algorithms that sample neighbouring trees need this number.

**Ranked trees.** A ranked tree on leaves $\{l_1, \dots, l_n\}$ is a rooted binary phylogenetic tree whose $n - 1$ internal nodes carry distinct ranks $1, \dots, n-1$ increasing towards the root (the root has rank $n - 1$).

**Moves.** A **horizontal SPR (HSPR) move** prunes the subtree below a non-root edge, removes the node $i$ (of rank $i$) at its top, and reattaches the subtree at a new node of the same rank $i$ on another edge spanning that rank. A **rank move** swaps the ranks of two nodes with consecutive ranks that are not joined by an edge. The graph **HSPR** joins trees differing by one HSPR move; **RSPR** joins trees differing by one HSPR move or one rank move. The **neighbours** of a tree $T$ in one of these graphs are the trees joined to $T$ by an edge of that graph.

**Theorem.** A tree $T$ with $k$ pairs of consecutive ranks admitting a rank move has exactly $(n-1)(n-2)$ HSPR neighbours and $(n-1)(n-2) + k$ RSPR neighbours.

## Expansion

For the neighbour count, at each rank $i$ there are two subtrees that can be pruned and, after pruning, $n - 1 - i$ edges spanning rank $i$ other than the one carrying the node of rank $i$; summing $2(n-1-i)$ over $i = 1, \dots, n-1$ gives $(n-1)(n-2)$, independent of tree shape, while rank moves add one neighbour per admissible rank swap.

## Sources

- L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft", Bulletin of Mathematical Biology 86 (2024) 24, Theorem 5, <https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682).
