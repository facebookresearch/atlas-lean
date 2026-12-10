# Recurrence for partitions with a known root part

This page concerns the transmission trees that are compatible with a fixed rooted binary phylogeny, viewed as admissible partitions of its nodes. It asks how many of these partitions place the root in the same part as a given tip, and how these numbers are computed for all subtrees.

Let $T$ be a rooted binary phylogeny without branch lengths, with root $r$, children $r_L, r_R$ and tips $t_1, \dots, t_n$, each tip the one sample of its host. An admissible partition of the node set of $T$ is a partition in which each part contains exactly one tip and the nodes of each part induce a connected subgraph of $T$. $\mathcal{P}(T)$ is the set of admissible partitions. For a node $u$, $T_u$ is the subtree of $T$ that consists of $u$, all its descendants and the edges between them (a single tip when $u$ is a tip), regarded as a tree in its own right. $T^*$ is the tree obtained from $T$ by attaching a single extra tip to the root of $T$ by one edge, and $\mathcal{P}(T^*)$ is its set of admissible partitions, so $T_{r_L}^*$ and $T_{r_R}^*$ are $T_{r_L}$ and $T_{r_R}$ with one extra tip attached at their roots. Let $\mathcal{P}_i(T) \subseteq \mathcal{P}(T)$ be the partitions in which $r$ lies in the same part as $t_i$, so $\sum_i |\mathcal{P}_i(T)| = |\mathcal{P}(T)|$, and $|\mathcal{P}_1(T)| = 1$ when $T$ is the single tip $t_1$. For a tip $t_i$ of a subtree $T_u$, $\mathcal{P}_i(T_u)$ is defined in the same way with $T_u$ in place of $T$.

**Proposition.** If $T$ has at least two tips, then for each $i$,
$$|\mathcal{P}_i(T)| = \begin{cases} |\mathcal{P}_i(T_{r_L})|\;|\mathcal{P}(T_{r_R}^{*})| & \text{if } t_i \in T_{r_L},\\ |\mathcal{P}_i(T_{r_R})|\;|\mathcal{P}(T_{r_L}^{*})| & \text{if } t_i \in T_{r_R}.\end{cases}$$
All values $|\mathcal{P}_i(T_u)|$ over internal nodes $u$ are computed by one postorder traversal in $O(n^2)$ time.

## Depends on

- [Counting transmission trees compatible with a phylogeny](counting-transmission-trees-compatible-with-a-phylogeny.md)

## Proof depends on

- [Counting transmission trees compatible with a phylogeny](counting-transmission-trees-compatible-with-a-phylogeny.md)

## Expansion

If $r$ shares $t_i$'s part and $t_i$ lies in the left subtree, the left subtree must be partitioned with its root also in $t_i$'s part, counted by $|\mathcal{P}_i(T_{r_L})|$, while the right subtree's root is free to join $r$'s part or not, counted by $|\mathcal{P}(T_{r_R}^*)|$; this is the proposition.

## Sources

- M. D. Hall, C. Colijn, "Transmission trees on a known pathogen phylogeny: enumeration and sampling", Molecular Biology and Evolution 36(6) (2019) 1333–1343, Proposition 4 (section "Enumeration of Partitions with a Known Root Part"), <https://doi.org/10.1093/molbev/msz058>, PMCID PMC6526902.
