# Hanan-grid reduction for tumour copy-number phylogenies

**Problem.** Let $S \subset \mathbb{Z}_{\ge 0}^d$ be the set of distinct copy-number patterns observed over $d$ probes. The weight of an edge between $x, y \in \mathbb{R}^d$ is the rectilinear distance $\|x - y\|_1 = \sum_{i=1}^d |x_i - y_i|$, the minimum number of single-gene gains and losses turning $x$ into $y$. A rectilinear Steiner minimum tree (RSMT) of $S$ is a tree of least total weight whose vertex set contains $S$ and possibly additional Steiner points. Observed patterns may be internal vertices (a sampled clone can be ancestral to another), which is why algorithms that require terminals to be leaves do not apply.

**Theorem (Hanan, Snyder).** For each $P \in S$ and axis $i$, let $N(P, i)$ be the hyperplane through $P$ orthogonal to axis $i$, and let $I_H(S)$ be the set of points $Q$ with $Q_i \in \{P_i : P \in S\}$ for every $i$ (the intersection points of the Hanan grid). There is an RSMT of $S$ all of whose Steiner points lie in $I_H(S)$.

Hence an exact algorithm enumerates subsets $T \subseteq I_H(S) \setminus S$ and returns the cheapest minimum spanning tree of $S \cup T$ under $\|\cdot\|_1$. With copy numbers in $\{0, \dots, m - 1\}$ there are at most $s = m^d$ candidates and, with $n = |S \cup T| \le |S| + s$, the running time is $O(2^s\, n^2 d)$ (Prim's algorithm on the complete distance graph). The source states $O(2^s\, n \log n)$, which undercounts the $n(n-1)/2$ edges of that graph.

A lower bound on the weight of every spanning tree lets most candidate subsets be skipped without computing their minimum spanning tree: [An incident-weight lower bound for spanning trees](incident-weight-lower-bound-for-spanning-trees.md).

## Expansion

Intuitively, Snyder's theorem extends Hanan's two-dimensional grid argument: in an optimal rectilinear tree any Steiner coordinate not shared with a terminal can be slid along its axis toward a terminal coordinate without increasing length, since the length is piecewise linear in that coordinate. Trees from the exact method or from a median-joining heuristic over Hanan-grid medians then yield statistics such as the subtree sizes below the root's children, which differ between primary tumours and their metastases.

## Sources

- S. A. Chowdhury, S. E. Shackney, K. Heselmeyer-Haddad, T. Ried, A. A. Schäffer, R. Schwartz, "Phylogenetic analysis of multiprobe fluorescence in situ hybridization data from tumor cell populations", Bioinformatics 29 (2013) i189–i198, Sections 2.1–2.3 and 2.5 (Theorems 1 and 2, Algorithm 1), <https://doi.org/10.1093/bioinformatics/btt205> (PMC3694640).
