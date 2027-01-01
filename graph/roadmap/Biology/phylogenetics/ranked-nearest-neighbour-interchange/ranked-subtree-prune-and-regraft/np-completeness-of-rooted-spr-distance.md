# NP-completeness of rooted SPR distance

This page records, as background for ranked SPR treespaces, the computational complexity of the classical SPR distance between unranked rooted trees. It answers how hard it is to decide whether two trees are within a given number of SPR moves of each other.

**Rooted trees.** A rooted tree here is an unranked rooted binary phylogenetic tree whose $n$ leaves carry the distinct labels $l_1, \dots, l_n$.

**SPR distance.** A subtree prune and regraft (SPR) move cuts an edge of a rooted tree and reattaches the detached subtree at a different position in the tree. For two rooted trees $T$ and $R$ on the same leaves, $d_{\mathrm{SPR}}(T, R)$ is the minimum number of SPR moves that transform $T$ into $R$.

**Theorem.** For unranked rooted trees, deciding $d_{\mathrm{SPR}}(T, R) \le k$ is NP-complete, where the input is two rooted trees $T$ and $R$ on the same leaves and an integer $k$.

## Sources

- L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft", Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorem 1 (proof credited to Bordewich and Semple 2005), <https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682).
