# Connectivity of the HSPR and RSPR treespaces

This page concerns the two graphs on ranked trees that horizontal SPR moves (HSPR), and horizontal SPR moves together with rank moves (RSPR), define. It answers whether any two ranked trees are joined by a path, so that path lengths give distances.

**Ranked trees.** A ranked tree on leaves $\{l_1, \dots, l_n\}$ is a rooted binary phylogenetic tree whose $n - 1$ internal nodes carry distinct ranks $1, \dots, n-1$ increasing towards the root (the root has rank $n - 1$). It can be written as the list $[C_1, \dots, C_{n-1}]$ of the clusters induced by the nodes of rank $1, \dots, n-1$.

**Moves.** A **horizontal SPR (HSPR) move** prunes the subtree below a non-root edge, removes the node $i$ (of rank $i$) at its top, and reattaches the subtree at a new node of the same rank $i$ on another edge spanning that rank. A **rank move** swaps the ranks of two nodes with consecutive ranks that are not joined by an edge. The graph **HSPR** joins trees differing by one HSPR move; **RSPR** joins trees differing by one HSPR move or one rank move. Their path metrics are $d_{\mathrm{HSPR}}$ and $d_{\mathrm{RSPR}}$: $d_{\mathrm{HSPR}}(T, R)$ (and $d_{\mathrm{RSPR}}(T, R)$) is the least number of edges on a path from $T$ to $R$ in HSPR (and RSPR).

**Theorem.** HSPR and RSPR are connected, so $d_{\mathrm{HSPR}}$ and $d_{\mathrm{RSPR}}$ are metrics; already HSPR moves alone connect any two trees.

## Remarks

The source's claims beyond the statement above. Connectedness is essential because tree rearrangements are used for tree proposals in MCMC random walks (Collienne–Whidden–Gavryushkin, Section 3).

## Sources

- L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft", Bulletin of Mathematical Biology 86 (2024) 24, Section 2 (definitions), Section 3, Theorem 4 and Corollary 1, <https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682).
