# Running time of FSG string graph construction

This page concerns the running time of the whole FSG string graph algorithm. The time is measured in the number of reads, their length, and the cost of set operations on destination sets.

**Setting.** Let $R$ be a set of $n$ reads of length $m$ over a constant alphabet $\Sigma$, each terminated by a sentinel. Read $r_i$ *overlaps* $r_j$ if a nonempty suffix $\beta$ of $r_i$ is a prefix of $r_j$: $r_i = \alpha\beta$, $r_j = \beta\gamma$. Here $\beta$ is the overlap, and $\alpha$ the left extension of $r_j$.

**Arc-sets.** Write $\varepsilon$ for the empty string, and $R_P(\omega)$ for the reads with prefix $\omega$. For strings $\alpha$, $\beta \ne \varepsilon$ and a set $X\subseteq R_P(\beta)$, the arc-set $ARC(\alpha,\alpha\beta,X)$ is the set of pairs $(r_1,r_2)$ with $r_1\in R$, $\alpha\beta$ a suffix of $r_1$, $\beta$ a prefix of $r_2$ and $r_2 \in X$. Here $\alpha$ is its extension, $\beta$ its overlap and $X$ its destination set. The arc-set is *terminal* if $\alpha\beta$ is a read.

**FSG algorithm.** The FSG algorithm has two phases.

1. The overlap phase computes all overlaps.
2. The reduction phase processes arc-sets in clusters of common extension.

For each cluster, the reduction phase forms the union $D$ of the destination sets of its terminal arc-sets. It then replaces each other destination set $X$ by the difference $X\setminus D$. Let $d(n)$ be the time of one such union or difference on sets of at most $n$ reads. An $n$-bit vector represents a set of reads by one bit per read.

**Theorem.** The reduction phase handles $O(nm^2)$ arc-sets. With union and difference of destination sets costing $d(n)$, the total time is $O(nm\,d(n))$; with $n$-bit vectors the paper bounds it by $O(nm(n+m))$.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali and Raffaella Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587 (2016), Section 4 (complexity analysis, time of the entire algorithm), <https://doi.org/10.48550/arXiv.1604.03587>.
