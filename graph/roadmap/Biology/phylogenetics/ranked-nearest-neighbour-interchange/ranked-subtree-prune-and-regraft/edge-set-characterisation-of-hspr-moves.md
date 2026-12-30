# Edge-set characterisation of HSPR moves

This page describes horizontal SPR (HSPR) moves on ranked trees through the edges that a move removes and adds. It answers which changes to the edge set of a ranked tree are exactly the HSPR moves.

**Ranked trees.** A ranked tree on leaves $\{l_1, \dots, l_n\}$ is a rooted binary phylogenetic tree whose $n - 1$ internal nodes carry distinct ranks $1, \dots, n-1$ increasing towards the root (the root has rank $n - 1$). Leaves have rank $0$. The node of rank $i$ is written $i$. Edges are written $(u^+, u^-)$ for parent $u^+$ and child $u^-$, and $E(T)$ is the set of edges of a tree $T$. For nodes $u, v$ we write $u \prec v$ when the rank of $u$ is less than the rank of $v$.

**Moves.** A **horizontal SPR (HSPR) move** prunes the subtree below a non-root edge, removes the node $i$ (of rank $i$) at its top, and reattaches the subtree at a new node of the same rank $i$ on another edge spanning that rank. Here $i^+$ is the parent of $i$, $i^-$ is the child of $i$ that stays in place (the other child of $i$ is the root of the pruned subtree), and $(j^+, j^-)$ is the edge on which the subtree is reattached. A tree $T'$ is an **HSPR neighbour** of $T$ when $T'$ results from $T$ by one HSPR move.

**Theorem.** A tree $T'$ with $E(T') = E(T) \setminus \{(i^+, i), (i, i^-), (j^+, j^-)\} \cup \{(i^+, i^-), (j^+, i), (i, j^-)\}$ is an HSPR neighbour of $T$ iff $(i^+, i), (i, i^-), (j^+, j^-) \in E(T)$ and $j^- \prec i \prec j^+$.

## Remarks

The source's claims beyond the statement above. An HSPR move at rank $i$ that prunes the subtree with cluster $B$ and regrafts it onto the edge above the subtree with cluster $C$ leaves every cluster below rank $i$ unchanged, makes $B \cup C$ the cluster at rank $i$, and above rank $i$ removes $B$ from every cluster that contains $B$ but not $C$ and adds $B$ to every cluster that contains $C$ (Collienne–Whidden–Gavryushkin, Section 2, Theorem 3).

## Sources

- L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft", Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3, <https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682).
