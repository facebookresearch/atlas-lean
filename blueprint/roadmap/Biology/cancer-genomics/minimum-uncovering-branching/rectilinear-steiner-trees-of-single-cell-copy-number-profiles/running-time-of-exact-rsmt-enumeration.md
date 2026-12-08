# Running time of exact RSMT enumeration

This page concerns the cost of the exact algorithm that finds a rectilinear Steiner minimum tree of observed copy-number patterns. The algorithm enumerates sets of Hanan-grid candidate Steiner points and builds a minimum spanning tree for each set.

**Setting.** Let $S \subset \mathbb{Z}_{\ge 0}^d$ be the set of distinct copy-number patterns observed over $d$ probes. The weight of an edge between $x, y \in \mathbb{R}^d$ is the rectilinear distance $\|x - y\|_1 = \sum_{i=1}^d |x_i - y_i|$. A rectilinear Steiner minimum tree (RSMT) of $S$ is a tree of least total weight whose vertex set contains $S$ and possibly additional Steiner points. Let $I_H(S)$ be the set of points $Q$ with $Q_i \in \{P_i : P \in S\}$ for every $i$ (the intersection points of the Hanan grid). By the [Hanan-grid reduction of RSMT Steiner points](hanan-grid-reduction-of-rsmt-steiner-points.md), an exact algorithm enumerates subsets $T \subseteq I_H(S) \setminus S$ and returns the cheapest minimum spanning tree of $S \cup T$ under $\|\cdot\|_1$. The candidates are the points of $I_H(S) \setminus S$. Copy numbers are capped at a maximum value $m - 1$.

**Theorem.** With copy numbers in $\{0, \dots, m - 1\}$ there are at most $s = m^d$ candidates and, with $n = |S \cup T| \le |S| + s$, the running time is $O(2^s\, n^2 d)$ (Prim's algorithm on the complete distance graph).

The source states $O(2^s\, n \log n)$, which undercounts the $n(n-1)/2$ edges of that graph.

## Sources

- S. A. Chowdhury, S. E. Shackney, K. Heselmeyer-Haddad, T. Ried, A. A. Schäffer, R. Schwartz, "Phylogenetic analysis of multiprobe fluorescence in situ hybridization data from tumor cell populations", Bioinformatics 29 (2013) i189–i198, Section 2.3, Theorem 2 and its proof (Algorithm 1), <https://doi.org/10.1093/bioinformatics/btt205> (PMC3694640).
