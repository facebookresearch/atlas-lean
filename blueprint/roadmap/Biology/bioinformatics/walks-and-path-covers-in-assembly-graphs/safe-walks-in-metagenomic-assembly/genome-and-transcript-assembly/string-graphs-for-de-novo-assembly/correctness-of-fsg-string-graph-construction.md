# Correctness of FSG string graph construction

This page concerns FSG, an algorithm that builds the string graph of a set of sequencing reads from the FM-index of the reads alone, without access to the reads themselves. It asks which arcs the algorithm outputs.

**Setting.** Let $R$ be a set of $n$ reads of length $m$ over a constant alphabet $\Sigma$, each terminated by a sentinel. Read $r_i$ *overlaps* $r_j$ if a nonempty suffix $\beta$ of $r_i$ is a prefix of $r_j$: $r_i = \alpha\beta$, $r_j = \beta\gamma$. Here $\beta$ is the overlap, $\gamma$ the right extension of $r_i$, and $\alpha$ the left extension of $r_j$. The left extension $\alpha$ is the *extension* of the arc $(r_i,r_j)$. The **overlap graph** has an arc $(r_i,r_j)$ for each overlap. A path $\langle r_1,\dots,r_k\rangle$ spells the assembly $r_1\,rx_{1,2}\cdots rx_{k-1,k}$, where $rx_{i,j}$ is the right extension of $r_i$ with $r_j$. An arc $(r_1,r_3)$ is **transitive** (redundant) if some arc $(r_2,r_3)$ has an extension that is a suffix of the extension of $(r_1,r_3)$, so that $r_1 \to r_2 \to r_3$ spells the same string. An arc is **irreducible** if it is not transitive. The **string graph** is the overlap graph with all transitive arcs removed. As usual, $R$ is assumed substring-free: no read is a substring of another.

**FM-index.** The FM-index of $R$ consists of the Burrows–Wheeler transform of $R$, together with the counting functions used for backward search. The Burrows–Wheeler transform is the sequence of the characters that precede the suffixes of the reads, taken in lexicographic order of those suffixes. A string is represented by its interval of suffixes in this order.

**Arc-sets.** Write $\varepsilon$ for the empty string. Write $R_S(\omega)$ and $R_P(\omega)$ for the reads with suffix, respectively prefix, $\omega$. For strings $\alpha$, $\beta \ne \varepsilon$ and a set $X\subseteq R_P(\beta)$, the arc-set $ARC(\alpha,\alpha\beta,X)$ is the set of pairs $(r_1,r_2)$ with $r_1\in R$, $\alpha\beta$ a suffix of $r_1$, $\beta$ a prefix of $r_2$ and $r_2 \in X$. Here $\alpha$ is its extension, $\beta$ its overlap and $X$ its destination set. The arc-set is *terminal* if $\alpha\beta$ is a read of $R$.

**FSG algorithm.** The FSG algorithm has two phases.

1. The overlap phase computes every overlap $\beta$ and the basic arc-set $ARC(\varepsilon,\varepsilon\beta,R_P(\beta))$ of all arcs with overlap $\beta$. It finds the overlaps through potential overlaps. A *potential overlap* is a nonempty proper suffix of a read that also occurs in some read as a substring that is not a suffix.
2. The reduction phase processes arc-sets in clusters $C(\alpha)$, each the set of current arc-sets with extension $\alpha$. In a cluster, each terminal arc-set $ARC(\alpha,\alpha\beta,X)$ has its arcs $(\alpha\beta,x)$, $x\in X$, output. Its destination reads are then removed from the destination sets of the other arc-sets of the cluster. Each remaining arc-set is extended to $ARC(c\alpha,c\alpha\beta,\cdot)$ for each character $c$ such that $c\alpha\beta$ is a suffix of some read. These extended arc-sets form the cluster $C(c\alpha)$.

**Theorem.** Given only the FM-index (Burrows–Wheeler transform) of $R$, without access to the reads themselves, the FSG algorithm outputs exactly the arcs of the string graph.

## Expansion

Backward search in the FM-index enumerates, for each candidate overlap $\beta$, the interval of reads beginning with $\beta$ (via the sentinel-terminated suffixes) and the interval of suffixes ending reads with $\beta$. It does so in time proportional to $|\beta|$ and incrementally in $\beta$. Extending the left extension one character at a time ($\alpha \to c\alpha$) moves through the clusters. A destination read already reached by a shorter-extension irreducible arc (a terminal arc-set) is removed from longer-extension arc-sets. This removal is the transitivity test of [Transitivity test for arcs of the overlap graph](transitivity-test-for-arcs-of-the-overlap-graph.md). What remains are exactly the irreducible arcs.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali and Raffaella Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587 (2016), Section 3, Theorem (label theorem:correctness), and the data-representation section (operation on the FM-index only), <https://doi.org/10.48550/arXiv.1604.03587>.
