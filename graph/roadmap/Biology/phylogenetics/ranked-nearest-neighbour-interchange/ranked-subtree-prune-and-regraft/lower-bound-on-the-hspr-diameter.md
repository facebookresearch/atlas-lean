# Lower bound on the HSPR diameter

This page concerns how far apart two ranked trees on $n$ leaves can be in the HSPR graph, that is, the diameter of HSPR: the largest HSPR distance between two such trees. It gives a lower bound on this diameter in terms of $n$.

**Ranked trees.** A ranked tree on leaves $\{l_1, \dots, l_n\}$ is a rooted binary phylogenetic tree whose $n - 1$ internal nodes carry distinct ranks $1, \dots, n-1$ increasing towards the root (the root has rank $n - 1$).

**Moves.** A **horizontal SPR (HSPR) move** prunes the subtree below a non-root edge, removes the node $i$ (of rank $i$) at its top, and reattaches the subtree at a new node of the same rank $i$ on another edge spanning that rank. The graph **HSPR** joins trees differing by one HSPR move. Its path metric is $d_{\mathrm{HSPR}}$: $d_{\mathrm{HSPR}}(T, R)$ is the least number of HSPR moves that transform $T$ into $R$. For a real number $x$, $\lceil x \rceil$ is the least integer that is not less than $x$.

**Theorem.** For $n \ge 4$, there are trees $T, R$ with $d_{\mathrm{HSPR}}(T, R) \ge \lceil n/2 \rceil$, where $T$ and $R$ are ranked trees on $n$ leaves.

The source states the bound without a condition on $n$ and leaves the condition $n \ge 4$ implicit. For $n = 2$ there is only one ranked tree, and for $n = 3$ any two distinct ranked trees differ by one HSPR move, so the bound fails for $n \le 3$.

## Sources

- L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft", Bulletin of Mathematical Biology 86 (2024) 24, Section 2 (definitions), Section 3.1, Theorem 6, <https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682).
