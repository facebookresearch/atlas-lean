# Tripartition weight in O(nk) time

This page asks how much time it takes to compute the weight that the ASTRAL dynamic program gives one tripartition, by scoring it against every internal node of every input gene tree, when the gene trees may contain polytomies.

Let $L$ be a set of $n$ taxa and let the input be $k$ unrooted gene trees $g$ on $L$. A **partition** $M = M_1 \mid M_2 \mid \cdots \mid M_d$ is a collection of $d$ pairwise disjoint nonempty subsets of $L$; each internal node of degree $d$ of an unrooted gene tree defines one (a polytomy when $d \ge 4$). For a gene tree $g$, write $N(g)$ for the set of partitions defined by the internal nodes of $g$. A **tripartition** $T = (A \mid B \mid C)$ is a partition of $L$ with three parts, corresponding to an internal node of a binary species tree. Write $[d] = \{1, 2, \dots, d\}$ and

$$a_i = |A \cap M_i|, \qquad b_i = |B \cap M_i|, \qquad c_i = |C \cap M_i| \qquad (i \in [d]).$$

The quartet-intersection score of $T$ and $M$ is

$$\mathrm{QI}(T, M) = \sum_{i \in [d]} \; \sum_{j \in [d]\setminus\{i\}} \; \sum_{k \in [d]\setminus\{i,j\}} \frac{a_i + b_j + c_k - 3}{2}\, a_i b_j c_k ,$$

which counts the quartets $\{x, y, z, u\}$ whose topology $xy \mid zu$ is induced in the same way by both nodes. The factor $\tfrac12$ in the weight $w(T) = \sum_{g} \sum_{M \in N(g)} \tfrac12 \mathrm{QI}(T, M)$ has this origin: in binary trees a resolved quartet $xy \mid zu$ is induced at two internal nodes of each tree (the two ends of its internal path, with patterns $x \mid y \mid zu$ and $xy \mid z \mid u$), so a quartet shared by the species tree and a gene tree is counted at two matching node pairs.

**Theorem.** Since the degrees of all internal nodes of $k$ gene trees on $n$ leaves sum to $O(nk)$, the weight $w(T) = \sum_{g} \sum_{M \in N(g)} \tfrac12 \mathrm{QI}(T, M)$ of a tripartition against all gene trees is computable in $O(nk)$ time, whether or not the gene trees are binary.

## Sources

- C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, "ASTRAL-III: polynomial time species tree reconstruction from partially resolved gene trees", BMC Bioinformatics 19 (Suppl 6) (2018) 153, Corollary 2 (with Eq. 3), <https://doi.org/10.1186/s12859-018-2129-y>, PMCID PMC5998893.
